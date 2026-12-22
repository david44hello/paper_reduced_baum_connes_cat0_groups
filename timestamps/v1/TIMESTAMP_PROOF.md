# Cryptographic Timestamp Proof — paper_reduced_baum_connes_cat0_groups (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_reduced_baum_connes_cat0_groups (v1)`
- **Proof Package Generated:** `2026-12-22 16:11:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `63b21767e03efdd07d12867cdd0ae94666cced7d0d7e1204db16b7e37ed887d9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 16:11:40 UTC** (signed by DigiCert, serial `0xBD761D6B62F4A186AD2EAB928C3084F0`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 16:11 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `reduced_baum_connes_cat0_groups_v1.pdf` | 860,000 | `761443e011ed9489466179da6da6d7b86a35b0a3116c35cc488a6960c2f47ca5` |
| `reduced_baum_connes_cat0_groups_v1.tex` | 224,482 | `811c21ab730f240e803d5dce892afeb293142b0bed7f83cbcdf5776000c4982a` |
| `reduced_baum_connes_cat0_groups_v1_source.zip` | 67,375 | `67570f970758da15f0b59814b1d084120b1075791eb74009eed49bee318fbddb` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `63b21767e03efdd07d12867cdd0ae94666cced7d0d7e1204db16b7e37ed887d9`) at **`2026-12-22 16:11:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `reduced_baum_connes_cat0_groups_v1.pdf.tsr` certifies `reduced_baum_connes_cat0_groups_v1.pdf` (SHA-256 `761443e011ed9489466179da6da6d7b86a35b0a3116c35cc488a6960c2f47ca5`) at **`2026-12-22 16:11:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `63b21767e03efdd07d12867cdd0ae94666cced7d0d7e1204db16b7e37ed887d9`) — **Pending Bitcoin confirmation — submitted 2026-12-22 16:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `reduced_baum_connes_cat0_groups_v1.pdf.ots` certifies `reduced_baum_connes_cat0_groups_v1.pdf` (SHA-256 `761443e011ed9489466179da6da6d7b86a35b0a3116c35cc488a6960c2f47ca5`) — **Pending Bitcoin confirmation — submitted 2026-12-22 16:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25533819
- **GitHub:** https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25533819`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `reduced_baum_connes_cat0_groups_v1.pdf` and `reduced_baum_connes_cat0_groups_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
