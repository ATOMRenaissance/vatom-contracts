# vATOM contracts

CosmWasm contracts for vATOM, liquid staking for ATOM on the Cosmos Hub.

| Crate | Version | Purpose |
|---|---|---|
| `contracts/vatom` | 0.26.0 | Pools ATOM, delegates it across a validator set, and mints the `vATOM` receipt token |
| `contracts/rewards-vault` | 0.4.0 | Receives staking-reward withdrawals for the main contract; immutable |

## Deployment (Cosmos Hub, `cosmoshub-4`)

| Contract | Address | Code id | sha256 |
|---|---|---|---|
| vatom | `cosmos1htlzknjhgrltv9aksleejstawsq6x64rq3075gjlhhz8qlmllv8qnx5lfv` | 860 | `8c34ba1e5d6f3cdbdc8b28d9240912c469bca8dcc03be2918b618da8e446ef15` |
| rewards-vault | `cosmos1cw9f9nd6spdc6r4r36eg0c9mza8j89rugavckjhyemlpp0hy72mqvf0x2w` | 859 | `d2c2f2874555165e67a6946e6dd7b27729bac1a4c12a1e41a5348efd343eb616` |

## Reproducing the build

```sh
docker run --rm -v "$(pwd)":/code \
  --mount type=volume,source="$(basename "$(pwd)")_cache",target=/target \
  --mount type=volume,source=registry_cache,target=/usr/local/cargo/registry \
  cosmwasm/optimizer:0.17.0
cat artifacts/checksums.txt
```

The checksums above were reproduced from this tree with
`cosmwasm/optimizer@sha256:7e0b9229c1a4118d0c9a2af2e7f5d95a91f264c26a2ce5681c779926e74d7f85`.

## License

Apache-2.0. See `LICENSE` and `NOTICE`.
