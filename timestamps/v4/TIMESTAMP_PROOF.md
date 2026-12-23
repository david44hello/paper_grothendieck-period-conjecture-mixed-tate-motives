# Cryptographic Timestamp Proof — paper_grothendieck-period-conjecture-mixed-tate-motives (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_grothendieck-period-conjecture-mixed-tate-motives (v4)`
- **Proof Package Generated:** `2026-12-23 02:44:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `9f0de7b5400095b4a6aa95c6e487c6ac6d3595453bcebebac05854ae3a7883ba`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:44:14 UTC** (signed by DigiCert, serial `0xF0F72174F7C8D4C43F760FE25082E16C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:44 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `grothendieck_period_conjecture_mixed_tate_motives_v4.pdf` | 852,586 | `1517ea64ed3272b669893fb23e81238aed4549bba44b30ec9d5e5f29f529d250` |
| `grothendieck_period_conjecture_mixed_tate_motives_v4.tex` | 141,564 | `cff8370373a2ce6ff34b89e87d0939ed5999251bedf9cacb291960e12766b8a1` |
| `grothendieck_period_conjecture_mixed_tate_motives_v4_source.zip` | 41,237 | `763a1100c809a39308261185f648473c73575906be89b1398137a22261b8d2eb` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `9f0de7b5400095b4a6aa95c6e487c6ac6d3595453bcebebac05854ae3a7883ba`) at **`2026-12-23 02:44:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `grothendieck_period_conjecture_mixed_tate_motives_v4.pdf.tsr` certifies `grothendieck_period_conjecture_mixed_tate_motives_v4.pdf` (SHA-256 `1517ea64ed3272b669893fb23e81238aed4549bba44b30ec9d5e5f29f529d250`) at **`2026-12-23 02:44:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `9f0de7b5400095b4a6aa95c6e487c6ac6d3595453bcebebac05854ae3a7883ba`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `grothendieck_period_conjecture_mixed_tate_motives_v4.pdf.ots` certifies `grothendieck_period_conjecture_mixed_tate_motives_v4.pdf` (SHA-256 `1517ea64ed3272b669893fb23e81238aed4549bba44b30ec9d5e5f29f529d250`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549531
- **GitHub:** https://github.com/david44hello/paper_grothendieck-period-conjecture-mixed-tate-motives/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549531`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_grothendieck-period-conjecture-mixed-tate-motives/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_grothendieck-period-conjecture-mixed-tate-motives`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `grothendieck_period_conjecture_mixed_tate_motives_v4.pdf` and `grothendieck_period_conjecture_mixed_tate_motives_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
