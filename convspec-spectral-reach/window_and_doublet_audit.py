"""Private deterministic ConvSpec device-only rerun. No measured candidate launches.
Usage: python window_and_doublet_audit.py F6.xlsb F7.xlsb

Official publisher source workbooks for doi:10.1038/s41566-026-01891-6:
https://static-content.springer.com/esm/art%3A10.1038%2Fs41566-026-01891-6/MediaObjects/41566_2026_1891_MOESM6_ESM.xlsb
https://static-content.springer.com/esm/art%3A10.1038%2Fs41566-026-01891-6/MediaObjects/41566_2026_1891_MOESM7_ESM.xlsb
Only Fig. 2e, 3b, and 3d numeric cell payloads are read, no macros/formulas are run.
Requires NumPy and SciPy. Binary XLSB originals; never redistributes source data.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack, unpack_from
from zipfile import ZipFile

import numpy as np
from scipy.signal import find_peaks

HASHES = [
    "c4eefe300943b148c2ce1691a25728a0628da8e1c10c6d2d89a41988a17aba9c",
    "86b475e56bc01b0244476190fcfd1b35d54cec8edbbcb9178ecc671ffa3ee763",
]


def read_records(data):
    p = 0

    def varint(maxlen):
        nonlocal p
        value = 0
        for i in range(maxlen):
            q = data[p]
            p += 1
            value |= (q & 127) << (7*i)
            if q < 128:
                return value
        raise ValueError("Malformed XLSB integer")

    while p < len(data):
        tag, n = varint(2), varint(4)
        yield tag, data[p:p+n]
        p += n
    assert p == len(data)


def numeric(binzip, sheet, nrow, cols):
    a = np.full((nrow, len(cols)), np.nan)
    packed = binzip.read(f"xl/worksheets/sheet{sheet}.bin")
    index = {col:j for j,col in enumerate(cols)}
    row = -1
    for typ, b in read_records(packed):
        if typ == 0:
            row = unpack_from("<I", b)[0]
        if typ in (2,5) and 5 <= row < 5+nrow:
            col = unpack_from("<I", b)[0]
            if col not in index:
                continue
            if typ == 5:
                y = unpack_from("<d", b, 8)[0]
            else:
                u = unpack_from("<I", b, 8)[0]
                if u & 2:
                    y = unpack("<i", pack("<I", u))[0] >> 2
                else:
                    y = unpack("<d", pack("<II", 0, u & ~3))[0]
                if u & 1:
                    y /= 100
            a[row-5, index[col]] = y
    assert np.isfinite(a).all()
    assert np.min(a[:,1:]) >= 0
    return a


def run(f6, f7):
    for f,h in zip([f6, f7], HASHES):
        assert sha256(f.read_bytes()).hexdigest() == h, f
    with ZipFile(f6) as z:
        assert z.testzip() is None
        raw = numeric(z, 3, 3001, list(range(2,203)))[::-1]
    x = raw[:,0]
    assert np.all(np.diff(x)>0)
    A = raw[:,1:].T
    with ZipFile(f7) as z:
        assert z.testzip() is None
        dual = numeric(z,2,200,[2,15,16])
        broad = numeric(z,4,200,[2,3,4,6,7,9,10])
    pp = []
    for j in (1,2):
        loc, _ = find_peaks(dual[:,j], prominence=.1*np.max(dual[:,j]))
        assert len(loc)==2
        q = dual[loc,0]
        print("Fig3b final pair",j,"sampled peak locations cm^-1",q,"separation",np.ptp(q))
        pp.append(q)
    s = np.mean(pp[0])
    interp = lambda wn: np.array([np.interp(wn,x,aa) for aa in A])
    central = interp(s)
    doublet = .5*(interp(s-2.9)+interp(s+2.9))
    print("Model point spectral lines only; half-diff RMS / mean central-line output:",
          np.sqrt(np.mean((.5*(doublet-central))**2))/central.mean())
    for j in (1,3,5):
        ref, pred = broad[:,j], broad[:,j+1]
        u = np.fft.fft(ref)
        k = len(u)*np.fft.fftfreq(len(u))
        print("Fig3d",j,"archived L2 discrepancy",np.linalg.norm(ref-pred)/np.linalg.norm(ref),
              "reference L2 norm ratios |k|>40 and |k|>78",
              *(np.linalg.norm(u[abs(k)>q])/np.linalg.norm(u) for q in (40,78)))
    # Native wavenumber quadrature. Common padding is mathematical design, not
    # claimed out-of-band attenuation; an experiment needs verified common light.
    q = np.gradient(x)
    z = np.clip(np.minimum((x-6270)/24,(6540-x)/24),0,1)
    base = .5-.5*np.cos(np.pi*z)
    pad = .000125*((x>=6247)&(x<=6557))
    cs = np.cos(2*np.pi/(420/78)*(x-6405))
    cs -= (q*base)@cs/(q@base)
    cs /= np.max(abs(cs[base>0]))
    plus = base+pad+.2*base*cs
    minus = base+pad-.2*base*cs
    assert min(np.min(plus),np.min(minus))>=0
    assert abs(q@(plus-minus))<1e-10*(q@plus)
    mean = .5*(plus+minus)
    norm = lambda y: np.sqrt(q@(y*y))
    g = (plus-minus)*.5
    b = A@(q*mean)
    d = A@(q*g)
    print("Window full input separation / baseline L2:",norm(plus-minus)/norm(mean))
    print("Deterministic common-midpoint relative recovery floor:",norm(plus-minus)/(norm(plus)+norm(minus)))
    for label, k in [("all",slice(None)),("first 200",slice(0,200)),("omit first",slice(1,None)),("even",slice(0,None,2)),("odd",slice(1,None,2))]:
        print(label,"modeled half-difference RMS and peak / mean own window baseline, peak / local DC:",
              np.sqrt(np.mean(d[k]**2))/b[k].mean(),max(abs(d[k]))/b[k].mean(),max(abs(d[k]/b[k])))
    print("Peak-to-common-floor contrast within the padded band (dB):",
          10*np.log10(max(max(plus),max(minus))/.000125))


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("fig2_workbook",type=Path)
    cli.add_argument("fig3_workbook",type=Path)
    cli_args = cli.parse_args()
    run(cli_args.fig2_workbook,cli_args.fig3_workbook)
