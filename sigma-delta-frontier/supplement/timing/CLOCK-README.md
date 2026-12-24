# Clock-timing engineering supplement

A four-page standalone engineering note and all sources for the finite digital example. The mathematical converter is ideal; all output and implementation checks are simulations or symbolic checks of digital logic. No board, aperture, ADC, PLL, PVT, power, measured ENOB or physical timing behavior is certified.

## Build and read

clock-hardware-note.pdf is built from clock-hardware-note.tex, manuscript-clock-hardware.tex and figures/clock-book.pdf. Run pdfLaTeX twice with no shell escape on a normal TeX Live installation (article, Latin Modern, booktabs, AMS, graphicx, hyperref and geometry). Build dates/hashes can vary by fonts/toolchain. clock_timing_note.md gives complete finite-grid/stamp proof and derivations; clock_book_certificate.md supplies the integer-FFT enclosure, exact conditions, support/entropy/timing certificate lower bounds and nested-ROM option. The papers' oscillatory and arithmetic lemmas are prerequisites to their high-rate transfer, not reproved formally in this package.

## Generate behavior and certificates

Python 3.12.16; dependencies in requirements.txt. From an extracted copy with the results and figures directories present:

    export OPENBLAS_NUM_THREADS=1
    python3 -B clock_taps.py
    python3 -B clock_tap_cert.py
    python3 -B clock_book.py design
    python3 -B clock_book.py energy
    python3 -B clock_time_shift.py
    python3 -B clock_nested_book.py
    python3 -B clock_book_fig.py
    python3 -B phase_rom_check.py

Expected CSV data row counts: 248 tap/covariance checks; 36 direct-record certificates (32 distinct bitstreams); 7 per-rate table certificates; 120 matched clock policies; 18 explicit finite stamp-shift tests; 7 joint prefix-table certificates. The table files and bit SHA values identify exact integer data. The standard C-infinity response function comes from benchmark.py (included); only this function is used by the clock-side codes. Fixed-point interval decisions and Fourier geometry certificates do not certify numerical readout quadrature or record convergence.

## Synthesizable digital control

phase_enable.v has a fixed dyadic subdivision, phase_enable_modulo.v supports any selected integer up to the parameterized limit and rejects invalid indices. phase_book_128.v plus phase_book_128.mem implements a concrete small codebook with the high bits equal to the selected stratum. phase_rom_check.py verifies this memory against all 128 certified absolute master ticks. phase_enable_proof.v and phase_enable_modulo_proof.v compare behavior against independent countdown references. Reproduce with Yosys 0.72 / pinned optional YoWASP packages in requirements-hdl.txt; command name may be yowasp-yosys or yosys:

    yosys -p 'read_verilog -formal phase_enable.v phase_enable_proof.v; prep -flatten -top phase_enable_proof; chformal -lower; sat -seq 38 -verify -prove-asserts'
    yosys -p 'read_verilog -formal phase_enable_modulo.v phase_enable_modulo_proof.v; prep -flatten -top phase_enable_modulo_proof; chformal -lower; sat -seq 38 -verify -prove-asserts'
    yosys -p 'read_verilog phase_enable.v; synth -noabc -top phase_enable; stat'
    yosys -p 'read_verilog phase_enable_modulo.v; synth -noabc -top phase_enable_modulo; stat'
    yosys -p 'read_verilog phase_enable.v phase_book_128.v; synth -flatten -noabc -top phase_book_128; stat'

These bounded checks instantiate H=4 (or all integer H=1..4), timestamp width 5 and arbitrary synchronous start/stop/reset/indices; after reset, gate consumer sampling with sample_ce stable just before its rising master edge. Synthetic logic cell counts vary by tool and mapping. Output sample_ce is not an analog edge source. An integrated master/time reference and physical sampling support are essential. The comparator and additive-offset projects are separate.

## Audit boundaries

Clock manuscript baseline replication CSVs are not included here, nor private correspondence or raw tool logs. Their script definitions and versioned results belong to the main paper's own reproduction package. CLOCK-SYNTH-SUMMARY.txt is a reproducible summary without build paths. All new table/record data and CRC-independent SHA-256 manifest are supplied in this archive. Run sha256sum -c CLOCK-MANIFEST.sha256 in the extracted directory to check integrity.
