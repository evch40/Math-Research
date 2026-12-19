/* Checked benchmark values only. Source: evch40/Math-Research @ d8baf2d4d8bf0afb427d59ac04918fa1b9fe1d37.
 * This module is data, not a solver. Load it before the portfolio app.
 * Works as a classic browser script and as a CommonJS module.
 */
(function (root) {
  "use strict";
  const data = {
  "schemaVersion": 1,
  "source": {
    "commit": "d8baf2d4d8bf0afb427d59ac04918fa1b9fe1d37",
    "benchmarkUrl": "https://github.com/evch40/Math-Research/blob/d8baf2d4d8bf0afb427d59ac04918fa1b9fe1d37/stacked-chip-thermal/BENCHMARK.md",
    "modalJsonUrl": "https://github.com/evch40/Math-Research/blob/d8baf2d4d8bf0afb427d59ac04918fa1b9fe1d37/stacked-chip-thermal/recorded_modal.json",
    "sparseJsonUrl": "https://github.com/evch40/Math-Research/blob/d8baf2d4d8bf0afb427d59ac04918fa1b9fe1d37/stacked-chip-thermal/recorded_sparse.json",
    "paperUrl": "https://github.com/evch40/Math-Research/blob/d8baf2d4d8bf0afb427d59ac04918fa1b9fe1d37/stacked-chip-thermal/thermal.pdf",
    "solverUrl": "https://github.com/evch40/Math-Research/blob/d8baf2d4d8bf0afb427d59ac04918fa1b9fe1d37/stacked-chip-thermal/stacked_thermal_benchmark.py"
  },
  "models": {
    "modal": {
      "id": "modal",
      "title": "Refined layered silicon–bond model",
      "lateralSize_mm": [
        10,
        10
      ],
      "activeTiers": 3,
      "sidewallCondition": "adiabatic",
      "siliconThickness_um": 50,
      "bondThickness_um": 16,
      "siliconConductivity_W_mK": [
        130,
        130,
        130
      ],
      "siliconVolumetricHeatCapacity_J_m3K": 1610000,
      "bondLateralConductivity_W_mK": 0.55,
      "bondVolumetricHeatCapacity_J_m3K": 1500000,
      "outerContactResistance_K_mm2_W": 5,
      "nominalCoolingCoefficient_W_m2K": 20000,
      "weakBottomCoolingCoefficient_W_m2K": 20,
      "activeLocalCap_W_mm2": 0.25,
      "activeMeanPowerDensity_W_mm2": 0.125,
      "perTierTotalPower_W": 12.5,
      "bondResistance_K_mm2_W": 8,
      "meteredTier": "middle",
      "description": "A deterministic finite-volume replay of two workloads in a synthetic 10 × 10 mm laminate. The modeled bottom and top exterior temperature maps agree at every step, as do per-tier totals and each middle-tier meter. Absolute temperature and material-specific production limits are not estimated."
    },
    "sparse": {
      "id": "sparse",
      "title": "Local bump on a lumped laminate",
      "lateralSize_mm": [
        10,
        10
      ],
      "activeTiers": 3,
      "activeLinkResistance_K_mm2_W": 13.5,
      "activeLocalCap_W_mm2": 0.25,
      "perTierTotalPower_W": 12.5,
      "meteredTier": "middle",
      "nominalCoolingCoefficient_W_m2K": 20000,
      "horizon_s": 0.2,
      "timeStep_s": 0.0025,
      "description": "This separate synthetic 10 × 10 mm example compares a compact bump only; it uses a lumped vertical link, not the refined-layer modal workload or stack. The 4×4 meter witness is underresolved at 32 lateral cells per axis. These values are not general error bounds or evidence of a head-to-head sensor ranking.",
      "refinements": [
        {
          "lateralCellsPerAxis": 32,
          "tilesPerAxis": 1,
          "wholeRecordActivePeakGap_K": 0.6647141697347898,
          "sourceKey": "variants",
          "sourceRow": 0
        },
        {
          "lateralCellsPerAxis": 64,
          "tilesPerAxis": 1,
          "wholeRecordActivePeakGap_K": 0.6590790962018289,
          "sourceKey": "variants",
          "sourceRow": 1
        },
        {
          "lateralCellsPerAxis": 96,
          "tilesPerAxis": 1,
          "wholeRecordActivePeakGap_K": 0.6580290218237792,
          "sourceKey": "variants",
          "sourceRow": 2
        },
        {
          "lateralCellsPerAxis": 32,
          "tilesPerAxis": 2,
          "wholeRecordActivePeakGap_K": 0.45874227043314875,
          "sourceKey": "variants",
          "sourceRow": 3
        },
        {
          "lateralCellsPerAxis": 64,
          "tilesPerAxis": 2,
          "wholeRecordActivePeakGap_K": 0.41849651214649874,
          "sourceKey": "variants",
          "sourceRow": 4
        },
        {
          "lateralCellsPerAxis": 96,
          "tilesPerAxis": 2,
          "wholeRecordActivePeakGap_K": 0.4125435152282737,
          "sourceKey": "variants",
          "sourceRow": 5
        },
        {
          "lateralCellsPerAxis": 32,
          "tilesPerAxis": 4,
          "wholeRecordActivePeakGap_K": 0.30766453420369366,
          "sourceKey": "variants",
          "sourceRow": 6
        },
        {
          "lateralCellsPerAxis": 64,
          "tilesPerAxis": 4,
          "wholeRecordActivePeakGap_K": 0.19641059436007424,
          "sourceKey": "variants",
          "sourceRow": 7
        },
        {
          "lateralCellsPerAxis": 96,
          "tilesPerAxis": 4,
          "wholeRecordActivePeakGap_K": 0.17927362971398253,
          "sourceKey": "variants",
          "sourceRow": 8
        }
      ]
    },
    "tinyLP": {
      "id": "tinyLP",
      "title": "4 × 4 finite-cell point-probe example",
      "lateralCellsPerAxis": 4,
      "tilesPerAxis": 2,
      "steps": 3,
      "description": "On a separate tiny mesh, a linear program computes the largest final middle-tier peak rise above a uniform baseline compatible with fixed exact exterior and meter readings. These are positive deviations from that baseline, not pairwise peak gaps. The chosen point-probe sets are not optimized and cannot be compared numerically with the layered modal stack.",
      "placements": [
        {
          "id": "all_middle_cells",
          "observedLateralCells": [
            0,
            1,
            2,
            3,
            4,
            5,
            6,
            7,
            8,
            9,
            10,
            11,
            12,
            13,
            14,
            15
          ],
          "maxFinalMiddlePeakRiseFromBaseline_K": 0,
          "maximizerLateralCell": 0
        },
        {
          "id": "faces_and_tiles_only",
          "observedLateralCells": [],
          "maxFinalMiddlePeakRiseFromBaseline_K": 0.8314676258455055,
          "maximizerLateralCell": 1
        },
        {
          "id": "one_cell_per_quadrant",
          "observedLateralCells": [
            5,
            6,
            9,
            10
          ],
          "maxFinalMiddlePeakRiseFromBaseline_K": 0.8313142029086737,
          "maximizerLateralCell": 11
        },
        {
          "id": "single_central_cell",
          "observedLateralCells": [
            5
          ],
          "maxFinalMiddlePeakRiseFromBaseline_K": 0.8314669325108701,
          "maximizerLateralCell": 14
        },
        {
          "id": "two_diagonal_central_cells",
          "observedLateralCells": [
            5,
            10
          ],
          "maxFinalMiddlePeakRiseFromBaseline_K": 0.8313922688840735,
          "maximizerLateralCell": 12
        }
      ]
    }
  },
  "presets": [
    {
      "id": "four-meters",
      "title": "Four middle-tier meters",
      "modelId": "modal",
      "sourceRow": 5,
      "tilesPerAxis": 2,
      "tileCount": 4,
      "meterPitch_mm": 5,
      "bottomCooling_W_m2K": 20000,
      "topCooling_W_m2K": 20000,
      "observationTime_s": 0.15,
      "buriedPointGap_K": 0.7995675374023701,
      "activeStackPeakGap_K": 0.7995675374023694,
      "buriedPointErrorLowerBound_K": 0.39978376870118504,
      "activeStackPeakErrorLowerBound_K": 0.3997837687011847,
      "activeStackPeakIndistinguishableAtRoundoff": false,
      "exteriorResidual_K": 4.0956919164924654e-15,
      "powerDensityMin_W_mm2": 0.0025,
      "powerDensityMax_W_mm2": 0.2475,
      "lateralCellsPerAxis": 64,
      "dt_s": 0.0005,
      "siliconSubcells": 9,
      "bondSubcells": 9,
      "bondResistance_K_mm2_W": 8,
      "tilePowerResidual_W": 1.618679962202968e-18,
      "centeredSymmetricProbeGap_K": 8.668928611005345e-20,
      "offCenterPeakProbeGap_K": 0.7995675374023701,
      "snapshotMiddlePointGap_K": {
        "0.001": 0.13349770908104394,
        "0.01": 0.7629843171854324,
        "0.1": 0.7995675374023667
      },
      "interpretation": "With symmetric cooling, the fixed buried site and the peak across the active stack both differ by about 0.800 K."
    },
    {
      "id": "sixteen-meters",
      "title": "Sixteen middle-tier meters",
      "modelId": "modal",
      "sourceRow": 9,
      "tilesPerAxis": 4,
      "tileCount": 16,
      "meterPitch_mm": 2.5,
      "bottomCooling_W_m2K": 20000,
      "topCooling_W_m2K": 20000,
      "observationTime_s": 0.15,
      "buriedPointGap_K": 0.7277439189384463,
      "activeStackPeakGap_K": 0.7277439189384456,
      "buriedPointErrorLowerBound_K": 0.3638719594692231,
      "activeStackPeakErrorLowerBound_K": 0.3638719594692228,
      "activeStackPeakIndistinguishableAtRoundoff": false,
      "exteriorResidual_K": 1.1346939406934008e-15,
      "powerDensityMin_W_mm2": 0.0025,
      "powerDensityMax_W_mm2": 0.2475,
      "lateralCellsPerAxis": 64,
      "dt_s": 0.0005,
      "siliconSubcells": 9,
      "bondSubcells": 9,
      "bondResistance_K_mm2_W": 8,
      "tilePowerResidual_W": 5.146572187517129e-18,
      "centeredSymmetricProbeGap_K": 6.312172303409426e-19,
      "offCenterPeakProbeGap_K": 0.7277439189384463,
      "snapshotMiddlePointGap_K": {
        "0.001": 0.12655577659483402,
        "0.01": 0.6952788928076972,
        "0.1": 0.727743918938443
      },
      "interpretation": "The finer power grid leaves a 0.728 K active-stack peak difference for this particular constructed pair."
    },
    {
      "id": "weak-bottom",
      "title": "Four meters, weak bottom cooling",
      "modelId": "modal",
      "sourceRow": 11,
      "tilesPerAxis": 2,
      "tileCount": 4,
      "meterPitch_mm": 5,
      "bottomCooling_W_m2K": 20,
      "topCooling_W_m2K": 20000,
      "observationTime_s": 0.15,
      "buriedPointGap_K": 0.7995675374024157,
      "activeStackPeakGap_K": 1.0658141036401503e-14,
      "buriedPointErrorLowerBound_K": 0.39978376870120785,
      "activeStackPeakErrorLowerBound_K": 0,
      "activeStackPeakIndistinguishableAtRoundoff": true,
      "exteriorResidual_K": 1.213677763479494e-14,
      "powerDensityMin_W_mm2": 0.0025,
      "powerDensityMax_W_mm2": 0.2475,
      "lateralCellsPerAxis": 64,
      "dt_s": 0.0005,
      "siliconSubcells": 9,
      "bondSubcells": 9,
      "bondResistance_K_mm2_W": 8,
      "tilePowerResidual_W": 1.618679962202968e-18,
      "centeredSymmetricProbeGap_K": 8.668928611005839e-20,
      "offCenterPeakProbeGap_K": 0.7995675374024157,
      "snapshotMiddlePointGap_K": {
        "0.001": 0.13349770908104786,
        "0.01": 0.7629843171854751,
        "0.1": 0.7995675374024123
      },
      "interpretation": "The hotspot on an outer tier controls the active-stack peak in both workloads. Identical peaks do not make the buried point identifiable."
    }
  ],
  "comparisons": [
    {
      "id": "meter-count",
      "title": "Four meters versus sixteen",
      "modelId": "modal",
      "presetIds": [
        "four-meters",
        "sixteen-meters"
      ],
      "body": "For these two manufactured workloads in the same synthetic stack, a finer regional meter grid reduces the active-stack peak gap from 0.800 K to 0.728 K without eliminating it. Neither number is a worst-case optimum over workloads or a measured chip error."
    },
    {
      "id": "cooling-metric",
      "title": "Buried site versus hottest point anywhere",
      "modelId": "modal",
      "presetIds": [
        "four-meters",
        "weak-bottom"
      ],
      "body": "Weakening only the bottom cooling still permits a 0.800 K buried-site gap. The peak over the active stack barely changes because a warmer outer tier sets it for both workloads."
    },
    {
      "id": "sensor-aperture",
      "title": "Where the reading is taken matters",
      "modelId": "modal",
      "presetIds": [
        "four-meters"
      ],
      "body": "The product-of-cosines workload has equal positive and negative lobes within each meter tile. A symmetrically centered temperature average can also miss it. A probe off center at the mode’s largest response detects it. Moving or adding a probe can rule out this pair, not necessarily every hidden workload."
    },
    {
      "id": "separate-geometry",
      "title": "Keep the examples separate",
      "modelId": "tinyLP",
      "presetIds": [],
      "body": "The 4 × 4 cell optimization, compact-bump replay, and refined-layer replay answer different questions with different geometry, workloads, or readouts. Treat each as a separate example, not entries in one ranking."
    }
  ],
  "guidance": {
    "sameReadouts": "A regional meter measures the sum of heat in its tile, not where that heat is generated. One workload shifts heat inside each tile without changing its total. Small compensating shifts on the two outer active tiers keep their temperatures unchanged, so passive layers carry the same signal to the external faces while one buried site gets warmer.",
    "halfGap": "If two modeled workloads give identical readings, every estimator must assign them the same prediction. If their target temperatures differ by Δ, at least one prediction will be wrong by Δ/2 or more. This is a lower bound for the stated model, target, and readings, not a claim that a given device has that error.",
    "pointVsPeak": "A buried-site gap fixes a location on the middle tier at the final time. The active-stack peak takes the hottest active cell at any time separately for each workload; the hottest cell need not be at the buried site or on its tier.",
    "powerHeadroom": "The modeled sources stay positive in both workloads and under a common local cap of 0.25 W/mm². The construction requires independent freedom to redistribute power in all three active tiers. If a workload map is known or those variations cannot be made, this witness may not apply.",
    "noncomparable": "The modal, lumped sparse, and tiny optimization cases have different models, objectives, or observables. Do not mix their outputs into a hardware ranking. Values below about 10⁻¹³ K are roundoff diagnostics, not sensor accuracy. No case is a physical chip measurement.",
    "metricUnits": "In all physically dimensioned benchmark rows, values in kelvin denote rises over common ambient or gaps, not absolute temperatures. A temperature difference of 1 K equals a difference of 1 °C."
  }
};
  function freeze(value) {
    if (value !== null && typeof value === "object") {
      for (const child of Object.values(value)) freeze(child);
      Object.freeze(value);
    }
    return value;
  }
  freeze(data);
  if (typeof module === "object" && module.exports) module.exports = data;
  else root.ThermalExamples = data;
})(typeof window !== "undefined" ? window : globalThis);
