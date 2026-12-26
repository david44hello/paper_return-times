# Cryptographic Timestamp Proof — paper_return-times (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_return-times (v2)`
- **Proof Package Generated:** `2026-12-26 05:55:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ef5367f6482d0672727c82be2a64489ca2342ad188e26324b05ce59eeb36ff70`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 05:55:21 UTC** (signed by DigiCert, serial `0x209FA817871FBEB5E31756966CE6F7A6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 05:55 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `return_times_v2.pdf` | 964,596 | `02a40e5b2046239e43a53a6fbc6cbcc98a84055a43eb460ad40d62dab0608932` |
| `return_times_v2.tex` | 183,094 | `e583d9887d045226cda38ad2e878df21e01f72b4a1b21803dda24b0cc23dd7ae` |
| `return_times_v2_source.zip` | 54,675 | `8d489087cb60745ff0f2611f018233c8791fae5e4e8baf4354ac7caaf326e28f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ef5367f6482d0672727c82be2a64489ca2342ad188e26324b05ce59eeb36ff70`) at **`2026-12-26 05:55:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `return_times_v2.pdf.tsr` certifies `return_times_v2.pdf` (SHA-256 `02a40e5b2046239e43a53a6fbc6cbcc98a84055a43eb460ad40d62dab0608932`) at **`2026-12-26 05:55:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ef5367f6482d0672727c82be2a64489ca2342ad188e26324b05ce59eeb36ff70`) — **Pending Bitcoin confirmation — submitted 2026-12-26 05:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `return_times_v2.pdf.ots` certifies `return_times_v2.pdf` (SHA-256 `02a40e5b2046239e43a53a6fbc6cbcc98a84055a43eb460ad40d62dab0608932`) — **Pending Bitcoin confirmation — submitted 2026-12-26 05:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25648075
- **GitHub:** https://github.com/david44hello/paper_return-times/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25648075`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_return-times/tree/v2`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_return-times`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_return-times (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `return_times_v2.pdf` and `return_times_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
