# Cryptographic Timestamp Proof — paper_composite-correlation-limits (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_composite-correlation-limits (v2)`
- **Proof Package Generated:** `2026-12-23 04:12:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `584838c87dc593fd0c703c37885fcfdcf31de83eef5183fca92784f76fa2a428`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:12:18 UTC** (signed by DigiCert, serial `0xF584653D7A85818C6C928567B9E4F358`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:12 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `composite_correlation_limits_v2_frozen.pdf` | 1,119,410 | `1474b0d03b939e99d972c8481c0c5b24622fd63c1822041a0d1e381f8f3e33b9` |
| `composite_correlation_limits_v2.tex` | 118,504 | `7040380d76ae6b6e25bd3b745f3058cde13cff2805596a1187e1a5780f03065f` |
| `composite_correlation_limits_v2_source.zip` | 372,676 | `1328462900693cb695ae9173fceed530a9bb713add13a8e4b28e5995ac1c47cb` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `584838c87dc593fd0c703c37885fcfdcf31de83eef5183fca92784f76fa2a428`) at **`2026-12-23 04:12:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `composite_correlation_limits_v2_frozen.pdf.tsr` certifies `composite_correlation_limits_v2_frozen.pdf` (SHA-256 `1474b0d03b939e99d972c8481c0c5b24622fd63c1822041a0d1e381f8f3e33b9`) at **`2026-12-23 04:12:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `584838c87dc593fd0c703c37885fcfdcf31de83eef5183fca92784f76fa2a428`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `composite_correlation_limits_v2_frozen.pdf.ots` certifies `composite_correlation_limits_v2_frozen.pdf` (SHA-256 `1474b0d03b939e99d972c8481c0c5b24622fd63c1822041a0d1e381f8f3e33b9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551206
- **GitHub:** https://github.com/david44hello/paper_composite-correlation-limits/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551206`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_composite-correlation-limits/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_composite-correlation-limits`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `composite_correlation_limits_v2_frozen.pdf` and `composite_correlation_limits_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
