# Formal verification (Lean 4)

## Trust boundary, first

Read this before any theorem below.

- **Proved against the deployed code:** only `contracts/vatom/src/math.rs`, the pure functions
  that compute every amount the contract moves (minting, redemption, payouts, slash split,
  undelegation split, deposit allocation, reward vesting). The proofs are about a mechanical Lean
  translation of that file, not about a rewrite of it.
- **Trusted, not proved:** the Charon/Aeneas translation from Rust to Lean (at the commit pinned in
  `extracted/lakefile.toml`, which `extract.sh` enforces), Aeneas's Lean model of Rust integers and
  `Vec`, the Rust compiler and the wasm toolchain, and Lean's kernel with its three standard axioms.
- **Proved of a hand-written model only (`Vatom/`):** whole-contract properties such as
  conservation of funds, solvency of the claim reserve, the exchange rate never falling except by
  a slash, and the 7-entry unbonding bound. The model describes the handlers; the handlers are not
  extracted, so these hold of the contract only as far as the handlers do what the model says.
  `Bridge.lean` proves the model's arithmetic equals the code's, not that the handlers match.
- **Not covered at all:** everything outside `math.rs`: storage, message handling, `cosmwasm-std`,
  the chain itself (slashing, end-of-block delivery, `MsgUndelegateResponse`), which validators
  receive a deposit, access control, and the rewards vault.

A proof is only as good as the property it states. This complements an independent audit; it does
not replace one.

## Layout

Machine-checked proofs about vATOM, in two layers that share one Lean toolchain (v4.36.0):

- **`extracted/`: proofs about the code that runs on chain.** Every value-moving formula lives in
  `contracts/vatom/src/math.rs`. [Charon](https://github.com/AeneasVerif/charon) and
  [Aeneas](https://github.com/AeneasVerif/aeneas) translate it to Lean
  (`extracted/VatomMath/Funs.lean`, generated, not written), and `Spec.lean` proves specifications
  of that translation. Every `+`, `-`, `*`, `/` and index in the translation fails exactly where the
  Rust would panic, so each specification also proves the function cannot panic.
- **`Vatom/`: a model of the contract's state machine**, written by hand: sequences of deposits,
  redemptions, folds and vesting; the whole-contract ledger; the 7-entry cadence.

`extracted/VatomMath/Bridge.lean` connects the two where the model describes a function the code
computes.

```sh
# needs elan (https://github.com/leanprover/elan); the toolchain is pinned in lean-toolchain
cd formal/extracted && lake exe cache get && cd -   # once: prebuilt Mathlib, which Aeneas's library needs
formal/check.sh         # the model: build + axiom audit
cd formal/extracted && lake build && lake env lean Axioms.lean   # the code-level proofs + axiom audit

# also re-derive the translation from math.rs (needs Charon/Aeneas at the pinned commit)
AENEAS_DIR=/path/to/aeneas formal/verify_all.sh   # all of the above, plus the extraction drift check
```

Every headline theorem is checked to rest only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). A `sorryAx` anywhere fails the scripts.

## About the deployed code (`extracted/`)

Each specification covers every input: what the function returns, and that it never panics. The
`*_live` theorems add that it **does** return for real inputs, where a `None` would revert the
transaction with `Overflow`. "Real" means amounts and weights below 2^64, which covers all ATOM in
existence many times over, and at most 64 entries, which is the contract's own ceiling.

| Theorem | Function in `math.rs` | Proved |
|---|---|---|
| `mul_spec`, `mul_div_total` | `mul`, `mul_div` | The exact product, or `None` exactly on overflow. `mul_div` returns `⌊a·b/c⌋` through any of three exact routes, and `None` only on a zero divisor or when even the product overflows. |
| `mul_div_route_a_live`, `pay_live` | `mul_div`, `pay` | With a ratio of at most 1.0, every effect the contract accepts, `pay` returns for **any** number of units, so a batch impaired by a total slash cannot make settlement revert. |
| `sum_loop_spec` | `sum` | The exact sum, or `None` exactly on overflow; terminates. |
| `mint_spec`, `redeem_due_spec`, `ratio_spec`, `pay_spec`, `join_units_spec`, `effective_spec`, `unvested_spec` | same | The documented formula, never a panic; minting and redemption never exceed the value deposited or burned. |
| `claim_payout_spec` | `claim_payout` | Never pays more than the batch has left; the last claim sweeps, any other is its rounded share. |
| `reconcile_spec` | `reconcile` | On a slash: the model's proportional split, books equal to the live delegation, and the vesting lump still within the pool. `None` only if an input is at least 2^64. |
| `process_split_spec` | `process_split` | The batch undelegates at most its backing; pool plus batch equal the live stake. |
| `split_spec`, `split_live` | `split` (`split_undelegation`, the governed top-up) | Parts total exactly `min(amount, Σ caps)`, none over its cap; returns for real inputs. |
| `allocate_amounts_spec`, `allocate_amounts_live` | `allocate_amounts` | Dispatches exactly the deposit; returns for every valid deposit; each always-included validator gets exactly `amount × weight / total_weight`. |

## Bridges (`extracted/VatomMath/Bridge.lean`)

| Theorem | Shows the code computes | So these model theorems hold of the code |
|---|---|---|
| `payout_matches_model` | `Payout.pay (Payout.ratio R T) u` | `pay_le_share`: no payout exceeds its exact share |
| `claim_payout_is_a_claims_step` | one step of `Payout.claims` | `claims_total`, `claims_shares`: a batch pays out exactly what it received; in any order every claim gets its rounded share |
| `mint_matches_model` | `Shares`' mint | `stake_rate_nondecreasing`: a deposit never lowers the rate |
| `reconcile_matches_model` | `Slash.backing'`, `Slash.pooled'` | `pooled_le`, `backing_le`, `batch_share`, `pool_share`: the slash split is fair to both sides |

## About the model only (`Vatom/`)

These describe how the handlers update state, and the handlers are not extracted, so they are
proved of the model and hold of the contract only as far as the handlers do what the model says.

| Theorem | Statement |
|---|---|
| `Vatom.run_rate` | No sequence of deposits, redemptions, folds and vesting lowers the exchange rate; only a slash can. |
| `Vatom.run_locked` | The locked 1 vATOM supply is never redeemed. |
| `Vatom.Contract.conservation` | Every uatom deposited, folded or donated is delegated, unbonding, in the bank, paid out, or slashed. |
| `Vatom.Contract.books_cover`, `books_exact_after`, `solvency` | The books never under-record stake and match it after each pricing operation; the claim reserve is always covered. |
| `Vatom.Cadence.never_eight`, `window_covers` | No 8 batches are unbonding on chain at once, including after the chain lengthens its period. The contract's counter releases slots at settlement, not expiry, which fails closed (see `Cadence.lean`). |
| `Vatom.Solvency.run_solvent` | The claim reserve never exceeds the balance, over any sequence of settlements and claims. |

The model has been run against mainnet: from the seed and the first 65 ATOM deposit it produces
the state the contract reports, and its `allocate` reproduces that deposit's `delegate` events to
the uatom.

The trust boundary is stated at the top of this file.
