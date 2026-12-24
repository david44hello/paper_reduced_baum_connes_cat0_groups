# Cryptographic Timestamp Proof — paper_reduced_baum_connes_cat0_groups (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_reduced_baum_connes_cat0_groups (v2)`
- **Proof Package Generated:** `2026-12-24 05:36:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `30aef03d8ca2e398e82e54b894efeb2f3f6362d1a8be2aca462f07a5c4f0461b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:36:11 UTC** (signed by DigiCert, serial `0x20EB73C35261A750DE57E1549AD72A17`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 05:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `reduced_baum_connes_cat0_groups_v2.pdf` | 883,622 | `1067af05048a4cf514670f126216d30797329e7e3c327b062ad1a5b3c466608c` |
| `reduced_baum_connes_cat0_groups_v2.tex` | 224,863 | `ffaba7d7d66b6a7e30d2bf92d4b6efe7ad857cd845720726e8e912909762aaaa` |
| `reduced_baum_connes_cat0_groups_v2_source.zip` | 67,426 | `b2a5897bb31d46e9f330ea718252ebe24aba0145818dba4189f9818563822709` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `30aef03d8ca2e398e82e54b894efeb2f3f6362d1a8be2aca462f07a5c4f0461b`) at **`2026-12-24 05:36:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `reduced_baum_connes_cat0_groups_v2.pdf.tsr` certifies `reduced_baum_connes_cat0_groups_v2.pdf` (SHA-256 `1067af05048a4cf514670f126216d30797329e7e3c327b062ad1a5b3c466608c`) at **`2026-12-24 05:36:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `30aef03d8ca2e398e82e54b894efeb2f3f6362d1a8be2aca462f07a5c4f0461b`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `reduced_baum_connes_cat0_groups_v2.pdf.ots` certifies `reduced_baum_connes_cat0_groups_v2.pdf` (SHA-256 `1067af05048a4cf514670f126216d30797329e7e3c327b062ad1a5b3c466608c`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25588521
- **GitHub:** https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25588521`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_reduced_baum_connes_cat0_groups (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `reduced_baum_connes_cat0_groups_v2.pdf` and `reduced_baum_connes_cat0_groups_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
