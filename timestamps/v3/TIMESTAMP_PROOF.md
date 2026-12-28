# Cryptographic Timestamp Proof — paper_reduced_baum_connes_cat0_groups (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_reduced_baum_connes_cat0_groups (v3)`
- **Proof Package Generated:** `2026-12-28 13:30:15 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `56778f4f63e1027ab9243332deef5c1beed6fa32b440dda2ddbdc9efbdf12002`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-28 13:30:09 UTC** (signed by DigiCert, serial `0x6381A7471E138E12EA8E6733265B796F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-28 13:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `reduced_baum_connes_cat0_groups_v3.pdf` | 1,059,135 | `0760b5a5a4937b034932a54a1deb597b7a2b42f1aa7c49c4a427f88dbbdf965c` |
| `reduced_baum_connes_cat0_groups_v3.tex` | 249,905 | `e52377cfd701b0428e90ef49022a176ea106c9ae0ef4bac29c44e0bc23003dcf` |
| `reduced_baum_connes_cat0_groups_v3_source.zip` | 184,435 | `b00539a63d6c9671772a5a14a36b9b3c13affbaedb046ab67a97c91a3055b88b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `56778f4f63e1027ab9243332deef5c1beed6fa32b440dda2ddbdc9efbdf12002`) at **`2026-12-28 13:30:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `reduced_baum_connes_cat0_groups_v3.pdf.tsr` certifies `reduced_baum_connes_cat0_groups_v3.pdf` (SHA-256 `0760b5a5a4937b034932a54a1deb597b7a2b42f1aa7c49c4a427f88dbbdf965c`) at **`2026-12-28 13:30:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `56778f4f63e1027ab9243332deef5c1beed6fa32b440dda2ddbdc9efbdf12002`) — **Pending Bitcoin confirmation — submitted 2026-12-28 13:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `reduced_baum_connes_cat0_groups_v3.pdf.ots` certifies `reduced_baum_connes_cat0_groups_v3.pdf` (SHA-256 `0760b5a5a4937b034932a54a1deb597b7a2b42f1aa7c49c4a427f88dbbdf965c`) — **Pending Bitcoin confirmation — submitted 2026-12-28 13:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/tree/v3
- **Wayback Machine** (`https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_reduced_baum_connes_cat0_groups (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `reduced_baum_connes_cat0_groups_v3.pdf` and `reduced_baum_connes_cat0_groups_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
