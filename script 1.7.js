/*******************************************************************************
 * AGE 418 - Practical Assignment 1
 * Section 1.7  Integrated Climate-Vegetation and Precision Agriculture Assessment
 * Kondoa and Bahi Districts, Dodoma Region, Tanzania
 * Sentinel-1 + Sentinel-2 + CHIRPS + ERA5-Land
 *
 * HOW TO RUN: set STEP = 1, press Run, then change to 2, 3, 4, 5, 6.
 ******************************************************************************/

var STEP = 1; // Change to 2, 3, 4, 5 or 6 and press Run

// ============================ SETTINGS ======================================
var PROJECT = 'm0dern-binder-516009-i1';
var NATIONAL_WARDS = 'projects/modern-binder-516009-i1/assets/en-1714652282-TANZANIA_2022PHC_WARD_SHAPEFILES';
var DRIVE_FOLDER = 'AGE418_1.7_integration';
var FIG = 'outputs/1.7_integration/figures/';
var INCLUDE_KONDOA_TOWN_COUNCIL = true;

var MONTH_YEARS = [2019, 2020, 2021, 2022, 2023, 2024, 2025, 2026];
var SEASON_YEARS = [2019, 2020, 2021, 2022, 2023, 2024, 2025];
var CHIRPS_ID = 'UCSB-CHC/CHIRPS/V3/DAILY_RNL';
var DRY_DAY_MM = 1;

var SEASON_MONTHS = [11, 12, 1, 2, 3, 4];
var Z_STRESS = 1.0;
var MIN_YEARS_Z = 3;
var MAX_LAG_MONTHS = 3;
var NW_LAGS = 2;
var BOOT_N = 1000;
var BOOT_BLOCK = 3;
var RIDGE_ALPHA = 1.0;
var N_CLUSTERS_WARD = 4;
var MORAN_PERM = 499;
var MIN_SEASONS_WARD = 5;
var RAIN_R = 0.6;
var HEAT_R = -0.6;
var HIGH_CV_Q = 0.75;
var LOW_NDVI_Q = 0.25;

var CS_THRESHOLD = 0.60;
var MAX_SCENE_CLOUD = 80;
var S2_BANDS = ['B2', 'B4', 'B5', 'B8', 'B8A', 'B11'];
var ORBIT_PASS = 'AUTO';

var STATS_SCALE = 300;
var CORR_SCALE = 1000;
var N_CLUSTERS_MAP = 4;
var CLUSTER_SAMPLE = 2000;
var RASTER_SCALE = 1000;

// ============================================================================
// PART A. PLAIN JAVASCRIPT STATISTICS
// ============================================================================
var MON_OPT = ['NDVI', 'EVI', 'NDMI', 'MSI', 'NIRv', 'NDRE'];
var MON_RAD = ['VH_dB', 'VV_dB', 'RVI'];
var MON_VARS = MON_OPT.concat(MON_RAD);

var isNum = function (v) {
  return typeof v === 'number' && isFinite(v);
};

var cleanRow = function (r) {
  var o = {};
  Object.keys(r).forEach(function (k) {
    var v = r[k];
    o[k] = (typeof v === 'number' && !isFinite(v)) || v === undefined ? null : v;
  });
  return o;
};

var makeRng = function (seed) {
  var s = seed >>> 0;
  return function () {
    s = (Math.imul(1664525, s) + 1013904223) >>> 0;
    return s / 4294967296;
  };
};

// ---- Basic statistics -------------------------------------------------------
var finiteOnly = function (a) {
  return a.filter(isNum);
};

var mean = function (a) {
  var b = finiteOnly(a);
  if (!b.length) return NaN;
  var s = 0;
  b.forEach(function (x) { s += x; });
  return s / b.length;
};

var sd = function (a) {
  var b = finiteOnly(a);
  if (b.length < 2) return NaN;
  var m = mean(b), s = 0;
  b.forEach(function (x) { s += (x - m) * (x - m); });
  return Math.sqrt(s / (b.length - 1));
};

var median = function (a) {
  var b = finiteOnly(a).sort(function (x, y) { return x - y; });
  if (!b.length) return NaN;
  var h = Math.floor(b.length / 2);
  return b.length % 2 ? b[h] : (b[h - 1] + b[h]) / 2;
};

var quantile = function (a, q) {
  var b = finiteOnly(a).sort(function (x, y) { return x - y; });
  if (!b.length) return NaN;
  var pos = (b.length - 1) * q;
  var lo = Math.floor(pos), hi = Math.ceil(pos);
  return b[lo] + (b[hi] - b[lo]) * (pos - lo);
};

var rankArr = function (a) {
  var idx = a.map(function (v, i) { return [v, i]; })
    .sort(function (p, q) { return p[0] - q[0]; });
  var r = new Array(a.length), i = 0;

  while (i < idx.length) {
    var j = i;
    while (j + 1 < idx.length && idx[j + 1][0] === idx[i][0]) {
      j++;
    }
    var avg = (i + j) / 2 + 1;
    for (var k = i; k <= j; k++) {
      r[idx[k][1]] = avg;
    }
    i = j + 1;
  }
  return r;
};

var normCdf = function (z) {
  var t = 1 / (1 + 0.2316419 * Math.abs(z));
  var d = 0.3989423 * Math.exp(-z * z / 2);
  var p = d * t * (0.3193815 + t * (-0.3565638 +
    t * (1.781478 + t * (-1.821256 + t * 1.330274))));
  return z > 0 ? 1 - p : p;
};

var pValueNormal = function (t) {
  return isNum(t) ? 2 * (1 - normCdf(Math.abs(t))) : NaN;
};

var pairsOf = function (x, y) {
  var xs = [], ys = [];
  for (var i = 0; i < x.length; i++) {
    if (isNum(x[i]) && isNum(y[i])) {
      xs.push(x[i]);
      ys.push(y[i]);
    }
  }
  return [xs, ys];
};

var pearson = function (x, y) {
  var pr = pairsOf(x, y);
  var xs = pr[0], ys = pr[1], n = xs.length;
  if (n < 3) return {r: NaN, n: n, p: NaN};

  var mx = mean(xs), my = mean(ys);
  var sxy = 0, sxx = 0, syy = 0;

  for (var j = 0; j < n; j++) {
    sxy += (xs[j] - mx) * (ys[j] - my);
    sxx += (xs[j] - mx) * (xs[j] - mx);
    syy += (ys[j] - my) * (ys[j] - my);
  }

  if (sxx === 0 || syy === 0) return {r: NaN, n: n, p: NaN};

  var r = sxy / Math.sqrt(sxx * syy);
  var z = n > 3 && Math.abs(r) < 1 ?
    0.5 * Math.log((1 + r) / (1 - r)) * Math.sqrt(n - 3) : NaN;

  return {r: r, n: n, p: pValueNormal(z)};
};

var spearman = function (x, y) {
  var pr = pairsOf(x, y);
  if (pr[0].length < 3) return {r: NaN, n: pr[0].length, p: NaN};
  return pearson(rankArr(pr[0]), rankArr(pr[1]));
};

var mannWhitney = function (a, b) {
  var x = finiteOnly(a), y = finiteOnly(b);
  var n1 = x.length, n2 = y.length;
  if (n1 < 3 || n2 < 3) return {U: NaN, p: NaN, n1: n1, n2: n2};

  var all = x.concat(y), r = rankArr(all), r1 = 0;
  for (var i = 0; i < n1; i++) r1 += r[i];

  var U1 = r1 - n1 * (n1 + 1) / 2;
  var N = n1 + n2, counts = {}, tie = 0;

  all.forEach(function (v) {
    counts[v] = (counts[v] || 0) + 1;
  });

  Object.keys(counts).forEach(function (k) {
    var t = counts[k];
    tie += t * t * t - t;
  });

  var varU = n1 * n2 / 12 * ((N + 1) - tie / (N * (N - 1)));
  if (varU <= 0) return {U: U1, p: NaN, n1: n1, n2: n2};

  return {
    U: U1,
    p: pValueNormal((U1 - n1 * n2 / 2) / Math.sqrt(varU)),
    n1: n1,
    n2: n2
  };
};

var blockBootstrapCI = function (x, y, block, nBoot, seed) {
  var pr = pairsOf(x, y);
  var xs = pr[0], ys = pr[1], L = xs.length;
  if (L < 3 * block) return [NaN, NaN];

  var rng = makeRng(seed || 1);
  var nb = Math.ceil(L / block), vals = [];

  for (var b = 0; b < nBoot; b++) {
    var bx = [], by = [];
    for (var q = 0; q < nb; q++) {
      var s0 = Math.floor(rng() * (L - block + 1));
      for (var j = 0; j < block && bx.length < L; j++) {
        bx.push(xs[s0 + j]);
        by.push(ys[s0 + j]);
      }
    }
    var c = pearson(bx, by);
    if (isNum(c.r)) vals.push(c.r);
  }

  return vals.length ?
    [quantile(vals, 0.025), quantile(vals, 0.975)] : [NaN, NaN];
};

// ---- Linear algebra and regression -----------------------------------------
var matT = function (A) {
  var T = [];
  for (var j = 0; j < A[0].length; j++) {
    var row = [];
    for (var i = 0; i < A.length; i++) row.push(A[i][j]);
    T.push(row);
  }
  return T;
};

var matMul = function (A, B) {
  var C = [];
  for (var i = 0; i < A.length; i++) {
    var row = [];
    for (var j = 0; j < B[0].length; j++) {
      var s = 0;
      for (var k = 0; k < B.length; k++) s += A[i][k] * B[k][j];
      row.push(s);
    }
    C.push(row);
  }
  return C;
};

var matVec = function (A, v) {
  return A.map(function (row) {
    var s = 0;
    for (var k = 0; k < v.length; k++) s += row[k] * v[k];
    return s;
  });
};

var invert = function (A) {
  var n = A.length, M = [], i, j, c;

  for (i = 0; i < n; i++) {
    var row = A[i].slice();
    for (j = 0; j < n; j++) row.push(i === j ? 1 : 0);
    M.push(row);
  }

  for (c = 0; c < n; c++) {
    var piv = c;
    for (i = c + 1; i < n; i++) {
      if (Math.abs(M[i][c]) > Math.abs(M[piv][c])) piv = i;
    }
    if (Math.abs(M[piv][c]) < 1e-12) return null;

    var tmp = M[c];
    M[c] = M[piv];
    M[piv] = tmp;

    var d = M[c][c];
    for (j = 0; j < 2 * n; j++) M[c][j] /= d;

    for (i = 0; i < n; i++) {
      if (i !== c) {
        var f = M[i][c];
        for (j = 0; j < 2 * n; j++) M[i][j] -= f * M[c][j];
      }
    }
  }

  return M.map(function (r) { return r.slice(n); });
};

var olsFit = function (X, y) {
  var Xt = matT(X);
  var inv = invert(matMul(Xt, X));
  if (!inv) return null;

  var beta = matVec(inv, matVec(Xt, y));
  var fit = matVec(X, beta);
  var n = y.length, k = X[0].length, ssr = 0, sst = 0, my = mean(y);

  var resid = y.map(function (v, i) { return v - fit[i]; });
  resid.forEach(function (e) { ssr += e * e; });
  y.forEach(function (v) { sst += (v - my) * (v - my); });

  return {
    beta: beta,
    inv: inv,
    resid: resid,
    n: n,
    k: k,
    r2: sst > 0 ? 1 - ssr / sst : NaN,
    sigma2: ssr / Math.max(1, n - k)
  };
};

var residAutocorr = function (e, g) {
  var num = 0, den = 0, dwn = 0, dwd = 0;

  for (var i = 0; i < e.length; i++) {
    dwd += e[i] * e[i];
    if (i > 0 && g[i] === g[i - 1]) {
      num += e[i] * e[i - 1];
      den += e[i - 1] * e[i - 1];
      dwn += (e[i] - e[i - 1]) * (e[i] - e[i - 1]);
    }
  }

  return {
    acf1: den > 0 ? num / den : NaN,
    dw: dwd > 0 ? dwn / dwd : NaN
  };
};

var hacOLS = function (X, y, g, L) {
  var f = olsFit(X, y);
  if (!f) return null;

  var n = f.n, k = f.k, S = [], a, b, t, l;
  for (a = 0; a < k; a++) S.push(new Array(k).fill(0));

  for (t = 0; t < n; t++) {
    for (a = 0; a < k; a++) {
      for (b = 0; b < k; b++) {
        S[a][b] += f.resid[t] * f.resid[t] * X[t][a] * X[t][b];
      }
    }
  }

  for (l = 1; l <= L; l++) {
    var w = 1 - l / (L + 1);
    for (t = l; t < n; t++) {
      if (g[t] !== g[t - l]) continue;
      var e2 = f.resid[t] * f.resid[t - l];

      for (a = 0; a < k; a++) {
        for (b = 0; b < k; b++) {
          S[a][b] += w * e2 *
            (X[t][a] * X[t - l][b] + X[t - l][a] * X[t][b]);
        }
      }
    }
  }

  var V = matMul(matMul(f.inv, S), f.inv);
  var scale = n / Math.max(1, n - k);
  var se = [], tt = [], p = [];

  for (a = 0; a < k; a++) {
    var s = Math.sqrt(Math.max(0, V[a][a] * scale));
    se.push(s);
    tt.push(f.beta[a] / s);
    p.push(pValueNormal(f.beta[a] / s));
  }

  var ac = residAutocorr(f.resid, g);
  return {
    beta: f.beta,
    se: se,
    p: p,
    r2: f.r2,
    n: n,
    dw: ac.dw,
    acf1: ac.acf1,
    rho: NaN
  };
};

// CORRECTED: no break statement; loop stops when convergence is reached.
var cochraneOrcutt = function (X, y, g) {
  var n = y.length, k = X[0].length, rho = 0;
  var f = null, it, t, a, rows = 0, converged = false;

  for (it = 0; it < 25 && !converged; it++) {
    var Xt = [], yt = [];

    for (t = 1; t < n; t++) {
      if (g[t] !== g[t - 1]) continue;

      var row = [];
      for (a = 0; a < k; a++) {
        row.push(X[t][a] - rho * X[t - 1][a]);
      }
      Xt.push(row);
      yt.push(y[t] - rho * y[t - 1]);
    }

    if (Xt.length <= k + 1) return null;

    f = olsFit(Xt, yt);
    if (!f) return null;

    rows = Xt.length;
    var e = [];

    for (t = 0; t < n; t++) {
      var fit = 0;
      for (a = 0; a < k; a++) fit += X[t][a] * f.beta[a];
      e.push(y[t] - fit);
    }

    var num = 0, den = 0;
    for (t = 1; t < n; t++) {
      if (g[t] === g[t - 1]) {
        num += e[t] * e[t - 1];
        den += e[t - 1] * e[t - 1];
      }
    }

    var newRho = den > 0 ? num / den : 0;
    newRho = Math.max(-0.95, Math.min(0.95, newRho));

    if (Math.abs(newRho - rho) < 1e-4) converged = true;
    rho = newRho;
  }

  var se = [], p = [];
  for (a = 0; a < k; a++) {
    var s = Math.sqrt(Math.max(0, f.inv[a][a] * f.sigma2));
    se.push(s);
    p.push(pValueNormal(f.beta[a] / s));
  }

  return {
    beta: f.beta,
    se: se,
    p: p,
    r2: f.r2,
    n: rows,
    rho: rho,
    dw: NaN,
    acf1: NaN
  };
};

var clusterOLS = function (X, y, cl) {
  var f = olsFit(X, y);
  if (!f) return null;

  var k = f.k, n = f.n, groups = {}, a, b, t;
  for (t = 0; t < n; t++) {
    (groups[cl[t]] = groups[cl[t]] || []).push(t);
  }

  var S = [];
  for (a = 0; a < k; a++) S.push(new Array(k).fill(0));

  var G = 0;
  Object.keys(groups).forEach(function (key) {
    G++;
    var sc = new Array(k).fill(0);
    groups[key].forEach(function (i) {
      for (var q = 0; q < k; q++) sc[q] += X[i][q] * f.resid[i];
    });
    for (a = 0; a < k; a++) {
      for (b = 0; b < k; b++) S[a][b] += sc[a] * sc[b];
    }
  });

  var V = matMul(matMul(f.inv, S), f.inv);
  var scale = G > 1 ? (G / (G - 1)) * ((n - 1) / Math.max(1, n - k)) : 1;
  var se = [], p = [];

  for (a = 0; a < k; a++) {
    var s = Math.sqrt(Math.max(0, V[a][a] * scale));
    se.push(s);
    p.push(pValueNormal(f.beta[a] / s));
  }

  return {beta: f.beta, se: se, p: p, r2: f.r2, n: n, clusters: G};
};

// ============ MONTHLY DISTRICT SERIES =======================================
var buildMonthly = function (rows) {
  rows = rows.slice().sort(function (a, b) {
    return a.year * 12 + a.month - (b.year * 12 + b.month);
  });

  var MS = {
    n: rows.length,
    year: rows.map(function (r) { return r.year; }),
    month: rows.map(function (r) { return r.month; }),
    v: {},
    z: {},
    group: []
  };

  ['rain', 'tmax'].concat(MON_VARS).forEach(function (k) {
    MS.v[k] = rows.map(function (r) { return isNum(r[k]) ? r[k] : NaN; });
    MS.z[k] = new Array(rows.length);

    for (var m = 1; m <= 12; m++) {
      var idx = [];
      MS.month.forEach(function (mm, i) {
        if (mm === m) idx.push(i);
      });

      var vals = idx.map(function (i) { return MS.v[k][i]; });
      var mu = mean(vals), s = sd(vals);
      var cnt = finiteOnly(vals).length;

      idx.forEach(function (i) {
        MS.z[k][i] = isNum(MS.v[k][i]) && cnt >= MIN_YEARS_Z && s > 0 ?
          (MS.v[k][i] - mu) / s : NaN;
      });
    }
  });

  for (var i = 0; i < rows.length; i++) {
    var seasonYear = MS.month[i] >= 11 ? MS.year[i] : MS.year[i] - 1;
    MS.group.push(
      SEASON_MONTHS.indexOf(MS.month[i]) >= 0 &&
      SEASON_YEARS.indexOf(seasonYear) >= 0 ? seasonYear : -1
    );
  }

  return MS;
};

var lagVal = function (MS, key, i, lag) {
  return i - lag >= 0 ? MS.z[key][i - lag] : NaN;
};

var inSeasonIdx = function (MS) {
  var o = [];
  for (var i = 0; i < MS.n; i++) {
    if (MS.group[i] >= 0) o.push(i);
  }
  return o;
};

var dateOf = function (MS, i) {
  return MS.year[i] + '-' + (MS.month[i] < 10 ? '0' : '') + MS.month[i];
};

var monthlyAnalysis = function (byDistrict) {
  var out = {
    corr: [], lags: [], reg: [], regSummary: [], heat: [],
    heatMonths: [], bins: [], radar: [], radarReg: [],
    season: [], seasonCorr: []
  };

  DISTRICT_NAMES.forEach(function (d) {
    var MS = byDistrict[d], idx = inSeasonIdx(MS);

    MON_VARS.forEach(function (resp) {
      ['rain', 'tmax'].forEach(function (drv) {
        var best = null;

        for (var lag = 0; lag <= MAX_LAG_MONTHS; lag++) {
          var xs = idx.map(function (i) { return lagVal(MS, drv, i, lag); });
          var ys = idx.map(function (i) { return MS.z[resp][i]; });
          var p = pearson(xs, ys), s = spearman(xs, ys);

          if (lag === 0) {
            out.corr.push({
              district: d, driver: drv, response: resp,
              pearson: p.r, spearman: s.r, n: p.n, p_approx: p.p
            });
          }

          var row = {
            district: d, driver: drv, response: resp,
            lag_months: lag, r: p.r, n: p.n,
            best_lag: 'no', ci95_low: null, ci95_high: null
          };

          out.lags.push(row);

          if (isNum(p.r) && (best === null || Math.abs(p.r) > Math.abs(best.r))) {
            best = row;
            best.xs = xs;
            best.ys = ys;
          }
        }

        if (best) {
          best.best_lag = 'yes';
          var ci = blockBootstrapCI(best.xs, best.ys, BOOT_BLOCK, BOOT_N, 11);
          best.ci95_low = ci[0];
          best.ci95_high = ci[1];
          delete best.xs;
          delete best.ys;
        }
      });
    });

    ['NDVI', 'EVI', 'NDMI', 'MSI', 'NIRv', 'RVI', 'VH_dB'].forEach(function (resp) {
      var X = [], y = [], g = [], dates = [];

      idx.forEach(function (i) {
        var row = [
          1,
          lagVal(MS, 'rain', i, 0),
          lagVal(MS, 'rain', i, 1),
          lagVal(MS, 'rain', i, 2),
          lagVal(MS, 'tmax', i, 0)
        ];

        if (row.every(isNum) && isNum(MS.z[resp][i])) {
          X.push(row);
          y.push(MS.z[resp][i]);
          g.push(MS.group[i]);
          dates.push(dateOf(MS, i));
        }
      });

      if (X.length < 20) return;

      var names = [
        'intercept',
        'rain_z (this month)',
        'rain_z (1 month earlier)',
        'rain_z (2 months earlier)',
        'Tmax_z (this month)'
      ];

      [
        ['OLS with Newey-West SE', hacOLS(X, y, g, NW_LAGS)],
        ['AR(1) errors (Cochrane-Orcutt)', cochraneOrcutt(X, y, g)]
      ].forEach(function (mdl) {
        var m = mdl[1];
        if (!m) return;

        names.forEach(function (nm, a) {
          out.reg.push({
            district: d, response: resp + '_z', model: mdl[0],
            term: nm, coef: m.beta[a], se: m.se[a],
            p_approx: m.p[a], n: m.n
          });
        });

        out.regSummary.push({
          district: d, response: resp + '_z', model: mdl[0],
          n: m.n, R2: m.r2,
          cumulative_rain_effect: m.beta[1] + m.beta[2] + m.beta[3],
          tmax_effect: m.beta[4],
          durbin_watson: m.dw,
          resid_autocorr_lag1: m.acf1,
          ar1_rho: m.rho
        });
      });
    });

    var other = {NDVI: [], NDMI: [], MSI: []};
    var hd = {NDVI: [], NDMI: [], MSI: []};

    idx.forEach(function (i) {
      var tz = MS.z.tmax[i], rz = MS.z.rain[i];
      if (!(isNum(tz) && isNum(rz))) return;

      var isHD = tz > Z_STRESS && rz < 0;

      ['NDVI', 'NDMI', 'MSI'].forEach(function (v) {
        (isHD ? hd : other)[v].push(MS.z[v][i]);
      });

      if (tz > Z_STRESS &&
          (MS.z.NDMI[i] < -Z_STRESS || MS.z.NDVI[i] < -Z_STRESS)) {
        out.heatMonths.push({
          district: d,
          month: dateOf(MS, i),
          tmax: MS.v.tmax[i],
          tmax_z: tz,
          rain_mm: MS.v.rain[i],
          rain_z: rz,
          NDVI_z: MS.z.NDVI[i],
          NDMI_z: MS.z.NDMI[i],
          MSI_z: MS.z.MSI[i]
        });
      }
    });

    ['NDVI', 'NDMI', 'MSI'].forEach(function (v) {
      var t = mannWhitney(hd[v], other[v]);
      out.heat.push({
        district: d,
        response: v + '_z',
        n_hot_dry_months: finiteOnly(hd[v]).length,
        n_other_months: finiteOnly(other[v]).length,
        median_hot_dry: median(hd[v]),
        median_other: median(other[v]),
        median_difference: median(hd[v]) - median(other[v]),
        mannwhitney_p_approx: t.p
      });
    });

    [
      ['Tmax anomaly below -0.5 sd', -99, -0.5],
      ['Tmax anomaly -0.5 to +0.5 sd', -0.5, 0.5],
      ['Tmax anomaly above +0.5 sd', 0.5, 99]
    ].forEach(function (bn) {
      var sel = idx.filter(function (i) {
        var t = MS.z.tmax[i];
        return isNum(t) && t >= bn[1] && t < bn[2];
      });

      out.bins.push({
        district: d,
        tmax_class: bn[0],
        n_months: sel.length,
        mean_NDVI_z: mean(sel.map(function (i) { return MS.z.NDVI[i]; })),
        mean_NDMI_z: mean(sel.map(function (i) { return MS.z.NDMI[i]; })),
        mean_MSI_z: mean(sel.map(function (i) { return MS.z.MSI[i]; })),
        mean_rain_z: mean(sel.map(function (i) { return MS.z.rain[i]; }))
      });
    });

    ['RVI', 'VH_dB', 'VV_dB'].forEach(function (rv) {
      ['NDVI', 'EVI', 'NDMI', 'NIRv'].forEach(function (ov) {
        for (var lag = -1; lag <= 1; lag++) {
          var xs = idx.map(function (i) { return lagVal(MS, rv, i, lag); });
          var ys = idx.map(function (i) { return MS.z[ov][i]; });
          var c = pearson(xs, ys);

          out.radar.push({
            district: d, radar: rv, optical: ov,
            radar_leads_by_months: lag, r: c.r, n: c.n
          });
        }
      });
    });

    [['NDVI', 'RVI'], ['NDVI', 'VH_dB'], ['NDMI', 'VH_dB'], ['NDMI', 'RVI']]
      .forEach(function (pr) {
        var X = [], y = [], g = [];

        idx.forEach(function (i) {
          if (isNum(MS.z[pr[1]][i]) && isNum(MS.z[pr[0]][i])) {
            X.push([1, MS.z[pr[1]][i]]);
            y.push(MS.z[pr[0]][i]);
            g.push(MS.group[i]);
          }
        });

        if (X.length < 15) return;

        var m = hacOLS(X, y, g, NW_LAGS);
        if (m) {
          out.radarReg.push({
            district: d,
            optical_response: pr[0] + '_z',
            radar_predictor: pr[1] + '_z',
            slope: m.beta[1],
            se: m.se[1],
            p_approx: m.p[1],
            R2: m.r2,
            n: m.n,
            durbin_watson: m.dw
          });
        }
      });

    var seasons = {};

    for (var i = 0; i < MS.n; i++) {
      if (MS.group[i] < 0) continue;

      var s = seasons[MS.group[i]] = seasons[MS.group[i]] ||
        {rain: [], tmax: [], ndvi: [], ndmi: [], rvi: [], vh: []};

      s.rain.push(MS.v.rain[i]);
      s.tmax.push(MS.v.tmax[i]);

      if (MS.month[i] === 2 || MS.month[i] === 3) {
        s.ndvi.push(MS.v.NDVI[i]);
        s.ndmi.push(MS.v.NDMI[i]);
        s.rvi.push(MS.v.RVI[i]);
        s.vh.push(MS.v.VH_dB[i]);
      }
    }

    var srows = [];

    Object.keys(seasons).forEach(function (yk) {
      var s = seasons[yk];

      if (s.rain.length === 6 && s.rain.every(isNum)) {
        srows.push({
          district: d,
          season: yk + '/' + String(parseInt(yk, 10) + 1).slice(2),
          season_rain_mm: s.rain.reduce(function (a, b) { return a + b; }, 0),
          tmax_mean: mean(s.tmax),
          NDVI_FebMar: mean(s.ndvi),
          NDMI_FebMar: mean(s.ndmi),
          RVI_FebMar: mean(s.rvi),
          VH_FebMar: mean(s.vh)
        });
      }
    });

    var rz = srows.map(function (r) { return r.season_rain_mm; });
    var rm = mean(rz), rs = sd(rz);

    srows.forEach(function (r) {
      r.rain_class = r.season_rain_mm < rm - 0.5 * rs ?
        'dry' : (r.season_rain_mm > rm + 0.5 * rs ? 'wet' : 'normal');
      out.season.push(r);
    });

    [
      ['NDVI_FebMar', 'season rainfall vs NDVI (Feb-Mar)'],
      ['NDMI_FebMar', 'season rainfall vs NDMI (Feb-Mar)'],
      ['RVI_FebMar', 'season rainfall vs RVI (Feb-Mar)'],
      ['VH_FebMar', 'season rainfall vs VH (Feb-Mar)']
    ].forEach(function (p) {
      var sp = spearman(
        srows.map(function (r) { return r.season_rain_mm; }),
        srows.map(function (r) { return r[p[0]]; })
      );

      out.seasonCorr.push({
        district: d, relation: p[1],
        n_seasons: sp.n, spearman_rho: sp.r, p_approx: sp.p
      });
    });

    ['NDVI_FebMar', 'NDMI_FebMar'].forEach(function (v) {
      var sp = spearman(
        srows.map(function (r) { return r.tmax_mean; }),
        srows.map(function (r) { return r[v]; })
      );

      out.seasonCorr.push({
        district: d,
        relation: 'season Tmax vs ' + v.replace('_FebMar', '') + ' (Feb-Mar)',
        n_seasons: sp.n,
        spearman_rho: sp.r,
        p_approx: sp.p
      });
    });
  });

  return out;
};

// ============ WARD-BY-SEASON PANEL ==========================================
var simpleReg = function (x, y) {
  var pr = pairsOf(x, y), xs = pr[0], ys = pr[1], n = xs.length;
  if (n < 3) return {slope: NaN, r: NaN, n: n};

  var mx = mean(xs), my = mean(ys), sxy = 0, sxx = 0;
  for (var i = 0; i < n; i++) {
    sxy += (xs[i] - mx) * (ys[i] - my);
    sxx += (xs[i] - mx) * (xs[i] - mx);
  }

  return {slope: sxx > 0 ? sxy / sxx : NaN, r: pearson(xs, ys).r, n: n};
};

var haversine = function (lo1, la1, lo2, la2) {
  var R = 6371, rad = Math.PI / 180;
  var dLat = (la2 - la1) * rad, dLon = (lo2 - lo1) * rad;
  var a = Math.sin(dLat / 2) * Math.sin(dLat / 2) +
    Math.cos(la1 * rad) * Math.cos(la2 * rad) *
    Math.sin(dLon / 2) * Math.sin(dLon / 2);
  return 2 * R * Math.asin(Math.sqrt(a));
};

var moransI = function (v, lon, lat, nPerm, seed) {
  var idx = [];
  for (var i = 0; i < v.length; i++) {
    if (isNum(v[i]) && isNum(lon[i]) && isNum(lat[i])) idx.push(i);
  }

  var n = idx.length;
  if (n < 10) return {I: NaN, expected: NaN, p: NaN, n: n};

  var W = [], z = [], mu = mean(idx.map(function (i) { return v[i]; }));
  var a, b;
  idx.forEach(function (i) { z.push(v[i] - mu); });

  for (a = 0; a < n; a++) {
    var row = [], s = 0;
    for (b = 0; b < n; b++) {
      var w = a === b ? 0 :
        1 / Math.max(0.1, haversine(lon[idx[a]], lat[idx[a]], lon[idx[b]], lat[idx[b]]));
      row.push(w);
      s += w;
    }
    W.push(row.map(function (w) { return w / s; }));
  }

  var stat = function (zz) {
    var num = 0, den = 0;
    for (var p = 0; p < n; p++) {
      var s2 = 0;
      for (var q = 0; q < n; q++) s2 += W[p][q] * zz[q];
      num += zz[p] * s2;
      den += zz[p] * zz[p];
    }
    return num / den;
  };

  var obs = stat(z), rng = makeRng(seed || 5), perms = [];

  for (var it = 0; it < nPerm; it++) {
    var zz = z.slice();
    for (var k = n - 1; k > 0; k--) {
      var j = Math.floor(rng() * (k + 1));
      var t = zz[k];
      zz[k] = zz[j];
      zz[j] = t;
    }
    perms.push(stat(zz));
  }

  var pm = mean(perms), cnt = 0;
  perms.forEach(function (x) {
    if (Math.abs(x - pm) >= Math.abs(obs - pm)) cnt++;
  });

  return {
    I: obs,
    expected: -1 / (n - 1),
    p: (cnt + 1) / (nPerm + 1),
    n: n
  };
};

var kmeans = function (X, k, restarts, seed) {
  var rng = makeRng(seed || 3);
  var best = null, n = X.length, dim = X[0].length;

  var dist2 = function (a, b) {
    var s = 0;
    for (var q = 0; q < dim; q++) s += (a[q] - b[q]) * (a[q] - b[q]);
    return s;
  };

  for (var rs = 0; rs < restarts; rs++) {
    var cent = [X[Math.floor(rng() * n)].slice()];

    while (cent.length < k) {
      var d2 = X.map(function (x) {
        return Math.min.apply(null, cent.map(function (c) {
          return dist2(x, c);
        }));
      });

      var tot = d2.reduce(function (a, b) { return a + b; }, 0);
      var r = rng() * tot, acc = 0, pick = n - 1;
      var foundPick = false;

      // CORRECTED: loop condition replaces break.
      for (var i = 0; i < n && !foundPick; i++) {
        acc += d2[i];
        if (acc >= r) {
          pick = i;
          foundPick = true;
        }
      }

      cent.push(X[pick].slice());
    }

    var lab = new Array(n).fill(-1);
    var converged = false;

    // CORRECTED: loop condition replaces break.
    for (var iter = 0; iter < 100 && !converged; iter++) {
      var changed = false;

      for (var p = 0; p < n; p++) {
        var bj = 0, bd = Infinity;

        for (var j = 0; j < k; j++) {
          var dd = dist2(X[p], cent[j]);
          if (dd < bd) {
            bd = dd;
            bj = j;
          }
        }

        if (lab[p] !== bj) {
          lab[p] = bj;
          changed = true;
        }
      }

      var sums = [], cnt = new Array(k).fill(0);
      for (var j2 = 0; j2 < k; j2++) sums.push(new Array(dim).fill(0));

      for (var p2 = 0; p2 < n; p2++) {
        cnt[lab[p2]]++;
        for (var q = 0; q < dim; q++) {
          sums[lab[p2]][q] += X[p2][q];
        }
      }

      for (var j3 = 0; j3 < k; j3++) {
        if (cnt[j3] > 0) {
          cent[j3] = sums[j3].map(function (s) { return s / cnt[j3]; });
        }
      }

      if (!changed) converged = true;
    }

    var inertia = 0;
    for (var p3 = 0; p3 < n; p3++) {
      inertia += dist2(X[p3], cent[lab[p3]]);
    }

    var sizes = new Array(k).fill(0);
    lab.forEach(function (l) { sizes[l]++; });

    if (sizes.every(function (s) { return s > 0; }) &&
        (best === null || inertia < best.inertia)) {
      best = {labels: lab.slice(), inertia: inertia};
    }
  }

  return best;
};

// Leave-one-season-out ridge regression of within-ward anomalies
var loso = function (rows, xcols, ycol) {
  var d = rows.filter(function (r) {
    return isNum(r[ycol]) &&
      xcols.every(function (c) { return isNum(r[c]); });
  });

  var seasons = {};
  d.forEach(function (r) { seasons[r.season_year] = true; });
  var sy = Object.keys(seasons);

  if (sy.length < 4 || d.length < 30) {
    return {r2cv: NaN, rmse: NaN, n: d.length, coef: null};
  }

  var meansOf = function (list) {
    var m = {};

    list.forEach(function (r) {
      var o = m[r.ward_id] = m[r.ward_id] ||
        {n: 0, y: 0, x: new Array(xcols.length).fill(0)};

      o.n++;
      o.y += r[ycol];
      xcols.forEach(function (c, j) { o.x[j] += r[c]; });
    });

    Object.keys(m).forEach(function (k) {
      m[k].y /= m[k].n;
      m[k].x = m[k].x.map(function (v) { return v / m[k].n; });
    });

    return m;
  };

  var fitRidge = function (list, mu) {
    var Xd = list.map(function (r) {
      return xcols.map(function (c, j) {
        return r[c] - mu[r.ward_id].x[j];
      });
    });

    var yd = list.map(function (r) {
      return r[ycol] - mu[r.ward_id].y;
    });

    var scale = xcols.map(function (c, j) {
      var s = sd(Xd.map(function (row) { return row[j]; }));
      return s > 0 ? s : 1;
    });

    var Xs = Xd.map(function (row) {
      return row.map(function (v, j) { return v / scale[j]; });
    });

    var A = matMul(matT(Xs), Xs);
    for (var a = 0; a < A.length; a++) A[a][a] += RIDGE_ALPHA;

    var inv = invert(A);

    return inv ? {
      beta: matVec(inv, matVec(matT(Xs), yd)),
      scale: scale,
      ysd: sd(yd)
    } : null;
  };

  var sseM = 0, sseB = 0, n = 0;

  sy.forEach(function (s) {
    var tr = d.filter(function (r) { return String(r.season_year) !== s; });
    var te = d.filter(function (r) { return String(r.season_year) === s; });

    var mu = meansOf(tr);
    var f = fitRidge(tr, mu);
    if (!f) return;

    te.forEach(function (r) {
      if (!mu[r.ward_id]) return;

      var pred = mu[r.ward_id].y;

      xcols.forEach(function (c, j) {
        pred += f.beta[j] *
          (r[c] - mu[r.ward_id].x[j]) / f.scale[j];
      });

      sseM += (r[ycol] - pred) * (r[ycol] - pred);
      sseB += (r[ycol] - mu[r.ward_id].y) *
        (r[ycol] - mu[r.ward_id].y);
      n++;
    });
  });

  var muAll = meansOf(d);
  var fAll = fitRidge(d, muAll);
  var coef = null;

  if (fAll && fAll.ysd > 0) {
    coef = {};
    xcols.forEach(function (c, j) {
      coef[c] = fAll.beta[j] / fAll.ysd;
    });
  }

  return {
    r2cv: sseB > 0 ? 1 - sseM / sseB : NaN,
    rmse: n ? Math.sqrt(sseM / n) : NaN,
    n: n,
    coef: coef
  };
};

var EARLY_PRED = {
  rain_early: 'climate',
  Tmax_early: 'climate',
  NDVI_early: 'optical',
  NDMI_early: 'optical',
  NDRE_early: 'optical',
  VH_dB_early: 'radar',
  VV_dB_early: 'radar',
  RVI_early: 'radar'
};

var CONC_PRED = {
  rain_peak: 'climate',
  Tmax_peak: 'climate',
  NDMI_peak: 'optical',
  MSI_peak: 'optical',
  NDRE_peak: 'optical',
  VH_dB_peak: 'radar',
  VV_dB_peak: 'radar',
  RVI_peak: 'radar'
};

var TARGETS = ['NDVI_peak', 'NIRv_peak'];

var wardAnalysis = function (rows) {
  var out = {
    metrics: [], moran: [], clusters: [], profiles: [],
    panel: [], district: [], info: [], decision: []
  };

  rows.forEach(function (r) {
    r.ward_id = r.DISTRICT + '|' + r.WARD;
  });

  var byWard = {};
  rows.forEach(function (r) {
    (byWard[r.ward_id] = byWard[r.ward_id] || []).push(r);
  });

  var numeric = [
    'rain_season', 'Tmax_peak', 'NDVI_peak',
    'NDMI_peak', 'MSI_peak', 'RVI_peak', 'NIRv_peak'
  ];

  Object.keys(byWard).forEach(function (w) {
    var list = byWard[w];

    numeric.forEach(function (c) {
      var vals = list.map(function (r) { return r[c]; });
      var mu = mean(vals), s = sd(vals);

      list.forEach(function (r) {
        r[c + '_dm'] = isNum(r[c]) ? r[c] - mu : NaN;
        r[c + '_z'] = isNum(r[c]) && s > 0 ?
          (r[c] - mu) / s : NaN;
      });
    });
  });

  // Ward-level metrics
  Object.keys(byWard).forEach(function (w) {
    var list = byWard[w];

    var ok = list.filter(function (r) {
      return isNum(r.NDVI_peak) &&
        isNum(r.rain_season) &&
        isNum(r.Tmax_peak);
    });

    var m = {
      ward_id: w,
      DISTRICT: list[0].DISTRICT,
      WARD: list[0].WARD,
      LON: list[0].LON,
      LAT: list[0].LAT,
      AREA_KM2: list[0].AREA_KM2,
      n_seasons: ok.length
    };

    if (ok.length >= MIN_SEASONS_WARD) {
      var rr = simpleReg(
        ok.map(function (r) { return r.rain_season; }),
        ok.map(function (r) { return r.NDVI_peak; })
      );

      var nm = mean(ok.map(function (r) { return r.NDVI_peak; }));
      m.NDVI_mean = nm;
      m.NDVI_cv = nm > 0.05 ?
        sd(ok.map(function (r) { return r.NDVI_peak; })) / nm : NaN;
      m.slope_per_100mm = rr.slope * 100;
      m.r_rain = rr.r;

      m.r_Tmax = pearson(
        ok.map(function (r) { return r.Tmax_peak; }),
        ok.map(function (r) { return r.NDVI_peak; })
      ).r;

      m.r_RVI_NDVI = pearson(
        ok.map(function (r) { return r.RVI_peak; }),
        ok.map(function (r) { return r.NDVI_peak; })
      ).r;

      m.decline_mean = mean(ok.map(function (r) {
        return r.NDVI_peak - r.NDVI_late;
      }));

      m.MSI_mean = mean(ok.map(function (r) { return r.MSI_peak; }));
      m.dry_spell_mean = mean(ok.map(function (r) { return r.dry_spell_max; }));

      m.low_greenness_seasons = ok.filter(function (r) {
        return r.NDVI_peak_z < -Z_STRESS;
      }).length;

      m.moisture_stress_seasons = ok.filter(function (r) {
        return r.NDMI_peak_z < -Z_STRESS ||
          r.MSI_peak_z > Z_STRESS;
      }).length;
    }

    out.metrics.push(m);
  });

  var good = out.metrics.filter(function (m) {
    return isNum(m.NDVI_mean);
  });

  // District comparison
  [
    'NDVI_mean', 'NDVI_cv', 'slope_per_100mm',
    'r_rain', 'r_Tmax', 'r_RVI_NDVI', 'decline_mean'
  ].forEach(function (f) {
    var a = good.filter(function (m) {
      return m.DISTRICT === DISTRICT_NAMES[0];
    }).map(function (m) { return m[f]; });

    var b = good.filter(function (m) {
      return m.DISTRICT === DISTRICT_NAMES[1];
    }).map(function (m) { return m[f]; });

    var t = mannWhitney(a, b);
    var row = {metric: f, mannwhitney_p_approx: t.p};

    row[DISTRICT_NAMES[0] + '_median'] = median(a);
    row[DISTRICT_NAMES[1] + '_median'] = median(b);
    out.district.push(row);
  });

  // Spatial autocorrelation
  [
    'NDVI_mean', 'NDVI_cv', 'slope_per_100mm',
    'r_rain', 'r_Tmax', 'decline_mean'
  ].forEach(function (f) {
    var mi = moransI(
      good.map(function (m) { return m[f]; }),
      good.map(function (m) { return m.LON; }),
      good.map(function (m) { return m.LAT; }),
      MORAN_PERM,
      5
    );

    out.moran.push({
      variable: f,
      morans_I: mi.I,
      expected_I: mi.expected,
      p_permutation: mi.p,
      n_wards: mi.n
    });
  });
  
  
  // Ward behaviour clusters
  var feats = [
    'NDVI_mean', 'NDVI_cv', 'slope_per_100mm',
    'r_Tmax', 'decline_mean'
  ];

  var cg = good.filter(function (m) {
    return feats.every(function (f) { return isNum(m[f]); });
  });

  if (cg.length >= N_CLUSTERS_WARD * 3) {
    var mus = feats.map(function (f) {
      return mean(cg.map(function (m) { return m[f]; }));
    });

    var sds = feats.map(function (f) {
      return sd(cg.map(function (m) { return m[f]; }));
    });

    var Xs = cg.map(function (m) {
      return feats.map(function (f, j) {
        return (m[f] - mus[j]) / sds[j];
      });
    });

    var km = kmeans(Xs, N_CLUSTERS_WARD, 20, 3);

    if (km) {
      cg.forEach(function (m, i) {
        m.cluster = km.labels[i];
      });

      for (var c = 0; c < N_CLUSTERS_WARD; c++) {
        var sel = cg.filter(function (m) { return m.cluster === c; });
        var p = {cluster: c, n_wards: sel.length};

        feats.forEach(function (f) {
          p[f] = mean(sel.map(function (m) { return m[f]; }));
        });

        DISTRICT_NAMES.forEach(function (dn) {
          p['wards_' + dn] = sel.filter(function (m) {
            return m.DISTRICT === dn;
          }).length;
        });

        out.profiles.push(p);
      }
    }
  }

  // Panel regression and radar-optical agreement
  var pr = rows.filter(function (r) {
    return isNum(r.NDVI_peak_dm) &&
      isNum(r.rain_season_dm) &&
      isNum(r.Tmax_peak_dm);
  });

  if (pr.length > 40) {
    var m = clusterOLS(
      pr.map(function (r) {
        return [1, r.rain_season_dm, r.Tmax_peak_dm];
      }),
      pr.map(function (r) { return r.NDVI_peak_dm; }),
      pr.map(function (r) { return r.ward_id; })
    );

    if (m) {
      [
        'intercept',
        'rainfall anomaly (mm)',
        'Tmax anomaly (deg C)'
      ].forEach(function (nm, a) {
        out.panel.push({
          model: 'peak NDVI anomaly of the ward, SE clustered by ward',
          term: nm,
          coef: m.beta[a],
          se: m.se[a],
          p_approx: m.p[a],
          R2: m.r2,
          n: m.n,
          wards: m.clusters
        });
      });
    }

    DISTRICT_NAMES.forEach(function (dn) {
      var q = rows.filter(function (r) { return r.DISTRICT === dn; });

      var c1 = pearson(
        q.map(function (r) { return r.RVI_peak_dm; }),
        q.map(function (r) { return r.NDVI_peak_dm; })
      );

      var c2 = pearson(
        q.map(function (r) { return r.rain_season_dm; }),
        q.map(function (r) { return r.NDVI_peak_dm; })
      );

      var c3 = pearson(
        q.map(function (r) { return r.rain_season_dm; }),
        q.map(function (r) { return r.RVI_peak_dm; })
      );

      var c4 = pearson(
        q.map(function (r) { return r.Tmax_peak_dm; }),
        q.map(function (r) { return r.NDVI_peak_dm; })
      );

      out.panel.push({
        model: dn + ': correlation of ward-season anomalies',
        term: 'RVI vs NDVI (radar vs optical)',
        coef: c1.r, se: null, p_approx: null,
        R2: null, n: c1.n, wards: null
      });

      out.panel.push({
        model: dn + ': correlation of ward-season anomalies',
        term: 'rainfall vs NDVI',
        coef: c2.r, se: null, p_approx: null,
        R2: null, n: c2.n, wards: null
      });

      out.panel.push({
        model: dn + ': correlation of ward-season anomalies',
        term: 'rainfall vs RVI (radar response to rain)',
        coef: c3.r, se: null, p_approx: null,
        R2: null, n: c3.n, wards: null
      });

      out.panel.push({
        model: dn + ': correlation of ward-season anomalies',
        term: 'Tmax vs NDVI (temperature stress)',
        coef: c4.r, se: null, p_approx: null,
        R2: null, n: c4.n, wards: null
      });
    });
  }

  // Indicator informativeness
  [
    ['early-season (Nov-Jan) predictors', EARLY_PRED],
    ['concurrent (Feb-Mar) predictors', CONC_PRED]
  ].forEach(function (h) {
    TARGETS.forEach(function (target) {
      var usable = Object.keys(h[1]);

      usable.forEach(function (name) {
        var r = loso(rows, [name], target);

        out.info.push({
          horizon: h[0],
          target: target,
          model: name,
          group: h[1][name],
          n_predictors: 1,
          R2_cv: r.r2cv,
          RMSE_cv: r.rmse,
          n: r.n,
          std_coefficient: r.coef ? r.coef[name] : null
        });
      });

      ['climate', 'optical', 'radar'].forEach(function (gname) {
        var cols = usable.filter(function (u) {
          return h[1][u] === gname;
        });

        var r = loso(rows, cols, target);

        out.info.push({
          horizon: h[0],
          target: target,
          model: 'all ' + gname + ' predictors',
          group: gname,
          n_predictors: cols.length,
          R2_cv: r.r2cv,
          RMSE_cv: r.rmse,
          n: r.n,
          std_coefficient: null
        });
      });

      var ra = loso(rows, usable, target);

      out.info.push({
        horizon: h[0],
        target: target,
        model: 'all predictors together',
        group: 'all',
        n_predictors: usable.length,
        R2_cv: ra.r2cv,
        RMSE_cv: ra.rmse,
        n: ra.n,
        std_coefficient: null
      });
    });
  });

  out.info.sort(function (a, b) {
    return (isNum(b.R2_cv) ? b.R2_cv : -9) -
      (isNum(a.R2_cv) ? a.R2_cv : -9);
  });

  // Decision-support screening rules
  var cvCut = quantile(
    good.map(function (m) { return m.NDVI_cv; }),
    HIGH_CV_Q
  );

  var lowCut = quantile(
    good.map(function (m) { return m.NDVI_mean; }),
    LOW_NDVI_Q
  );

  var text = {
    rain_limited: 'rainfall-limited: water harvesting, moisture conservation (mulch, tied ridges), plant on the first effective rains',
    heat_sensitive: 'heat-sensitive: adjust planting date, mulch or shade, heat-tolerant varieties',
    variable_between_seasons: 'variable between seasons: use early-season monitoring and flexible planting and input decisions',
    low_canopy_greenness: 'low canopy greenness: check soil fertility, crop type and management with field data'
  };

  good.forEach(function (m) {
    var f = {
      rain_limited: m.r_rain >= RAIN_R && m.slope_per_100mm > 0,
      heat_sensitive: m.r_Tmax <= HEAT_R,
      variable_between_seasons: m.NDVI_cv >= cvCut,
      low_canopy_greenness: m.NDVI_mean <= lowCut
    };

    var notes = Object.keys(text).filter(function (k) {
      return f[k];
    }).map(function (k) {
      return text[k];
    });

    out.decision.push({
      DISTRICT: m.DISTRICT,
      WARD: m.WARD,
      AREA_KM2: m.AREA_KM2,
      NDVI_mean: m.NDVI_mean,
      NDVI_cv: m.NDVI_cv,
      r_rain: m.r_rain,
      slope_per_100mm: m.slope_per_100mm,
      r_Tmax: m.r_Tmax,
      low_greenness_seasons: m.low_greenness_seasons,
      moisture_stress_seasons: m.moisture_stress_seasons,
      cluster: m.cluster,
      rain_limited: f.rain_limited ? 'yes' : 'no',
      heat_sensitive: f.heat_sensitive ? 'yes' : 'no',
      variable_between_seasons: f.variable_between_seasons ? 'yes' : 'no',
      low_canopy_greenness: f.low_canopy_greenness ? 'yes' : 'no',
      flags: notes.length,
      screening_notes: notes.length ?
        notes.join('; ') : 'no flag: routine monitoring',
      disclaimer: 'screening rule from ' + SEASON_YEARS.length +
        ' seasons of satellite data; validate with field data and extension officers'
    });
  });

  out.decision.sort(function (a, b) {
    return b.flags - a.flags;
  });

  return out;
};

// ============================================================================
// PART B. EARTH ENGINE: STUDY AREA, DATA AND LOADING
// ============================================================================
var DISTRICT_NAMES = ['Kondoa', 'Bahi'];
var COLOURS = {Kondoa: '1b9e77', Bahi: 'd95f02'};

var wards = ee.FeatureCollection(NATIONAL_WARDS)
  .filter(ee.Filter.eq('reg_name', 'Dodoma'))
  .filter(ee.Filter.inList('dist_name', DISTRICT_NAMES))
  .map(function (f) {
    return ee.Feature(f.geometry(), {
      DISTRICT: f.get('dist_name'),
      WARD: f.get('ward_name'),
      COUNCIL_SW: f.get('counc_name')
    });
  });

if (!INCLUDE_KONDOA_TOWN_COUNCIL) {
  wards = wards.filter(
    ee.Filter.stringContains('COUNCIL_SW', 'Mji').not()
  );
}

var districts = ee.FeatureCollection(
  DISTRICT_NAMES.map(function (name) {
    return ee.Feature(
      wards.filter(ee.Filter.eq('DISTRICT', name)).geometry().dissolve(1),
      {DISTRICT: name}
    );
  })
);

var studyArea = districts.geometry();
var bbox = studyArea.bounds(1);

var wardInfo = wards.map(function (f) {
  var c = f.geometry().centroid(1).coordinates();

  return f.set({
    LON: c.get(0),
    LAT: c.get(1),
    AREA_KM2: f.geometry().area(1).divide(1e6)
  });
});

var cropMask = ee.ImageCollection('ESA/WorldCover/v200')
  .first()
  .select('Map')
  .eq(40);
  
// ---- Map display and legends ------------------------------------------------
Map.add(ui.Panel([
  ui.Label('▲', {fontSize: '26px', margin: '0', padding: '0 0 0 2px'}),
  ui.Label('N', {fontSize: '16px', fontWeight: 'bold', margin: '-6px 0 0 6px'})
], null, {position: 'top-right', padding: '4px 10px'}));

var legendPanel = ui.Panel(
  null, null,
  {position: 'bottom-left', padding: '6px 10px'}
);
Map.add(legendPanel);

var showColourLegend = function (title, vis, unitLabel, source) {
  legendPanel.clear();

  legendPanel.add(ui.Label(title, {
    fontWeight: 'bold',
    fontSize: '13px',
    margin: '0 0 4px 0'
  }));

  var ramp = ee.Image.pixelLonLat()
    .select('longitude')
    .multiply((vis.max - vis.min) / 100)
    .add(vis.min)
    .visualize({
      min: vis.min,
      max: vis.max,
      palette: vis.palette
    });

  legendPanel.add(ui.Thumbnail({
    image: ramp,
    params: {bbox: '0,0,100,8', dimensions: '220x12'},
    style: {margin: '0'}
  }));

  legendPanel.add(ui.Panel([
    ui.Label(String(vis.min), {
      margin: '0',
      fontSize: '11px',
      width: '110px'
    }),
    ui.Label(vis.max + ' ' + unitLabel, {
      margin: '0',
      fontSize: '11px',
      width: '110px',
      textAlign: 'right'
    })
  ], ui.Panel.Layout.flow('horizontal')));

  legendPanel.add(ui.Label(source, {
    fontSize: '10px',
    color: '555555',
    maxWidth: '260px'
  }));
};

var showTextLegend = function (title, lines, source) {
  legendPanel.clear();

  legendPanel.add(ui.Label(title, {
    fontWeight: 'bold',
    fontSize: '13px',
    margin: '0 0 4px 0'
  }));

  lines.forEach(function (l) {
    legendPanel.add(ui.Label(l, {
      fontSize: '11px',
      margin: '0'
    }));
  });

  legendPanel.add(ui.Label(source, {
    fontSize: '10px',
    color: '555555',
    maxWidth: '260px'
  }));
};

var outlines = function () {
  Map.addLayer(
    ee.Image().byte().paint({
      featureCollection: wards,
      color: 1,
      width: 1
    }),
    {palette: 'ffffff'},
    'Ward boundaries'
  );

  Map.addLayer(
    ee.Image().byte().paint({
      featureCollection: districts,
      color: 1,
      width: 3
    }),
    {palette: '000000'},
    'District boundaries'
  );
};

var figCount = {};

var saveFig = function (step, name) {
  figCount[step] = (figCount[step] || 0) + 1;
  var n = figCount[step] < 10 ?
    '0' + figCount[step] : String(figCount[step]);

  print('Save figure as: ' + FIG +
    'F1_7_S' + step + '_' + n + '_' + name + '.png');
};

var D = function (y, m) {
  return ee.Date.fromYMD(y, m, 1);
};

var fallback = function (names) {
  return ee.Image.constant(
    names.map(function () { return 0; })
  ).rename(names).updateMask(ee.Image.constant(0));
};

var showRows = function (title, rows, cols) {
  if (!rows.length) {
    print(title + ' (no rows)');
    return;
  }

  print(
    title,
    ee.FeatureCollection(
      rows.map(function (r) {
        return ee.Feature(null, cleanRow(r));
      })
    ).select(cols, null, false)
  );
};

// ---- CHIRPS rainfall and ERA5-Land temperature ------------------------------
var chirps = ee.ImageCollection(CHIRPS_ID)
  .filterBounds(bbox)
  .select('precipitation');

var era = ee.ImageCollection('ECMWF/ERA5_LAND/DAILY_AGGR')
  .filterBounds(bbox)
  .select(['temperature_2m', 'temperature_2m_max'])
  .map(function (img) {
    return ee.Image(
      img.subtract(273.15)
        .rename(['Tmean', 'Tmax'])
        .copyProperties(img, ['system:time_start'])
    );
  });

var climateWindow = function (start, end) {
  var rainCol = chirps.filterDate(start, end);
  var eraCol = era.filterDate(start, end);

  var rain = ee.Image(ee.Algorithms.If(
    rainCol.size().gt(0),
    rainCol.sum().rename('rain'),
    fallback(['rain'])
  ));

  var tmax = ee.Image(ee.Algorithms.If(
    eraCol.size().gt(0),
    eraCol.select('Tmax').mean().rename('tmax'),
    fallback(['tmax'])
  ));

  return rain.addBands(tmax);
};

// ---- Sentinel-2 Level-2A and Cloud Score+ -----------------------------------
var l2aAll = ee.ImageCollection('COPERNICUS/S2_SR_HARMONIZED')
  .filterBounds(bbox);

var csPlus = ee.ImageCollection(
  'GOOGLE/CLOUD_SCORE_PLUS/V1/S2_HARMONIZED'
);

var withCloudScore = function (col) {
  return col
    .filter(ee.Filter.lte('CLOUDY_PIXEL_PERCENTAGE', MAX_SCENE_CLOUD))
    .linkCollection(csPlus, ['cs_cdf'])
    .filter(ee.Filter.listContains('system:band_names', 'cs_cdf'));
};

var maskL2A = function (img) {
  var scl = img.select('SCL');

  var sclOk = scl.neq(0)
    .and(scl.neq(1))
    .and(scl.neq(3))
    .and(scl.neq(8))
    .and(scl.neq(9))
    .and(scl.neq(10));

  var clear = img.select('cs_cdf')
    .gte(CS_THRESHOLD)
    .and(sclOk);

  return ee.Image(
    img.select(S2_BANDS)
      .divide(10000)
      .updateMask(clear)
      .copyProperties(img, ['system:time_start'])
  );
};

var fallbackOpt = fallback(MON_OPT);

var s2Period = function (start, end) {
  var sub = withCloudScore(
    l2aAll.filterDate(start, end)
  ).map(maskL2A);

  // Prevent empty Sentinel-2 windows from causing band-selection errors.
  var reflectance = ee.Image(ee.Algorithms.If(
    sub.size().gt(0),
    sub.median(),
    fallback(S2_BANDS)
  ));

  var b2 = reflectance.select('B2');
  var b4 = reflectance.select('B4');
  var b5 = reflectance.select('B5');
  var b8 = reflectance.select('B8');
  var b8a = reflectance.select('B8A');
  var b11 = reflectance.select('B11');

  var ndvi = b8.subtract(b4)
    .divide(b8.add(b4))
    .rename('NDVI');

  var img = ee.Image.cat([
    ndvi,

    b8.subtract(b4).multiply(2.5)
      .divide(
        b8.add(b4.multiply(6))
          .subtract(b2.multiply(7.5))
          .add(1)
      )
      .clamp(-1, 1.5)
      .rename('EVI'),

    b8.subtract(b11)
      .divide(b8.add(b11))
      .rename('NDMI'),

    b11.divide(b8)
      .clamp(0, 5)
      .rename('MSI'),

    ndvi.multiply(b8).rename('NIRv'),

    b8a.subtract(b5)
      .divide(b8a.add(b5))
      .rename('NDRE')
  ]);

  return img;
};

// ---- Sentinel-1 GRD IW -------------------------------------------------------
var s1All = ee.ImageCollection('COPERNICUS/S1_GRD')
  .filterBounds(bbox)
  .filterDate(
    MONTH_YEARS[0] + '-01-01',
    (MONTH_YEARS[MONTH_YEARS.length - 1] + 1) + '-01-01'
  )
  .filter(ee.Filter.eq('instrumentMode', 'IW'))
  .filter(ee.Filter.eq('resolution_meters', 10))
  .filter(ee.Filter.listContains(
    'transmitterReceiverPolarisation', 'VV'
  ))
  .filter(ee.Filter.listContains(
    'transmitterReceiverPolarisation', 'VH'
  ));

var passHist = ee.Dictionary(
  s1All.aggregate_histogram('orbitProperties_pass')
);

var passCounts = ee.List(passHist.values());

var autoPass = ee.String(
  passHist.keys().get(
    passCounts.indexOf(passCounts.reduce(ee.Reducer.max()))
  )
);

var pass = ORBIT_PASS === 'AUTO' ?
  autoPass : ee.String(ORBIT_PASS);

var s1Pre = function (img) {
  var db = img.select(['VV', 'VH']);

  var valid = db.select('VV').gt(-30)
    .and(db.select('VH').gt(-35));

  var cosTheta = img.select('angle')
    .multiply(Math.PI / 180)
    .cos();

  return ee.Image(
    db.multiply(Math.LN10 / 10)
      .exp()
      .divide(cosTheta)
      .updateMask(valid)
      .copyProperties(img, ['system:time_start'])
  );
};

var s1Window = function (start, end) {
  var sub = s1All
    .filterDate(start, end)
    .filter(ee.Filter.eq('orbitProperties_pass', pass))
    .map(s1Pre);

  // Prevent empty Sentinel-1 windows from causing band-selection errors.
  var lin = ee.Image(ee.Algorithms.If(
    sub.size().gt(0),
    sub.mean(),
    fallback(['VV', 'VH'])
  ));

  var vv = lin.select('VV');
  var vh = lin.select('VH');

  return ee.Image.cat([
    vv.log10().multiply(10).rename('VV_dB'),
    vh.log10().multiply(10).rename('VH_dB'),
    vh.multiply(4).divide(vv.add(vh)).rename('RVI')
  ]);
};

// ---- Monthly district series ------------------------------------------------
var monthFeatures = function (Y) {
  return ee.FeatureCollection(
    ee.List.sequence(1, 12).map(function (m) {
      var start = D(Y, m);
      var end = start.advance(1, 'month');

      var img = ee.Image.cat([
        climateWindow(start, end),
        s2Period(start, end).updateMask(cropMask),
        s1Window(start, end).updateMask(cropMask)
      ]);

      return img.reduceRegions({
        collection: districts,
        reducer: ee.Reducer.mean(),
        scale: STATS_SCALE,
        tileScale: 16
      }).map(function (f) {
        return f.set({year: Y, month: m});
      });
    })
  ).flatten();
};

var loadMonthly = function (onDone) {
  var rows = {Kondoa: [], Bahi: []};
  var i = 0;

  var next = function () {
    if (i >= MONTH_YEARS.length) {
      var byDistrict = {};

      DISTRICT_NAMES.forEach(function (d) {
        byDistrict[d] = buildMonthly(rows[d]);
      });

      print('Monthly data loaded: ' + MONTH_YEARS.length + ' years.');
      onDone(byDistrict, rows);
      return;
    }

    var Y = MONTH_YEARS[i++];

    monthFeatures(Y).evaluate(function (fc, err) {
      if (err || !fc) {
        print('Could not load year ' + Y + ': ' + err);
        next();
        return;
      }

      fc.features.forEach(function (f) {
        rows[f.properties.DISTRICT].push(f.properties);
      });

      print('Loaded ' + Y);
      next();
    });
  };

  print('Loading monthly series one year at a time...');
  next();
};

// ---- Ward-by-season table ---------------------------------------------------
var D2 = function (y, m) {
  return ee.Date.fromYMD(y, m, 1);
};

var windows = function (Y) {
  return {
    early: [
      D2(Y, 11),
      D2(Y + 1, 2)
    ],
    peak: [
      D2(Y + 1, 2),
      D2(Y + 1, 4)
    ],
    late: [
      D2(Y + 1, 4),
      D2(Y + 1, 5)
    ],
    season: [
      D2(Y, 11),
      D2(Y + 1, 5)
    ]
  };
};

var renameBands = function (img, names, suffix) {
  return img.select(names).rename(
    names.map(function (n) { return n + '_' + suffix; })
  );
};

var dryRunMax = function (col) {
  var sorted = col.sort('system:time_start');
  var firstImage = ee.Image(sorted.first());

  var zero = firstImage.select('precipitation')
    .multiply(0)
    .rename('run');

  var first = ee.List([
    zero,
    zero.rename('maxrun')
  ]);

  var res = ee.List(sorted.iterate(function (img, prev) {
    prev = ee.List(prev);

    var run = ee.Image(prev.get(0));
    var maxrun = ee.Image(prev.get(1));

    var dry = ee.Image(img)
      .select('precipitation')
      .lt(DRY_DAY_MM);

    var newRun = run.add(1).multiply(dry).rename('run');

    return ee.List([
      newRun,
      maxrun.max(newRun).rename('maxrun')
    ]);
  }, first));

  return ee.Image(res.get(1)).rename('dry_spell_max');
};

var seasonStack = function (Y) {
  var w = windows(Y);

  var rain = function (win, name) {
    return chirps.filterDate(win[0], win[1])
      .sum()
      .rename(name);
  };

  var tmax = function (win, name) {
    return era.filterDate(win[0], win[1])
      .select('Tmax')
      .mean()
      .rename(name);
  };

  var climate = ee.Image.cat([
    rain(w.early, 'rain_early'),
    rain(w.peak, 'rain_peak'),
    rain(w.late, 'rain_late'),
    rain(w.season, 'rain_season'),
    dryRunMax(chirps.filterDate(w.season[0], w.season[1])),
    tmax(w.early, 'Tmax_early'),
    tmax(w.peak, 'Tmax_peak'),
    tmax(w.season, 'Tmax_season')
  ]);

  var peak = s2Period(w.peak[0], w.peak[1]);
  var early = s2Period(w.early[0], w.early[1]);
  var late = s2Period(w.late[0], w.late[1]);

  var veg = ee.Image.cat([
    renameBands(peak, MON_OPT, 'peak'),
    renameBands(early, ['NDVI', 'NDMI', 'NDRE'], 'early'),
    renameBands(late, ['NDVI'], 'late')
  ]).updateMask(cropMask);

  var radar = ee.Image.cat([
    renameBands(s1Window(w.early[0], w.early[1]), MON_RAD, 'early'),
    renameBands(s1Window(w.peak[0], w.peak[1]), MON_RAD, 'peak')
  ]).updateMask(cropMask);

  return ee.Image.cat([climate, veg, radar]);
};

var loadWardPanel = function (onDone) {
  var rows = [];
  var i = 0;

  var next = function () {
    if (i >= SEASON_YEARS.length) {
      print('Ward panel loaded: ' + rows.length + ' ward-season rows.');
      onDone(rows);
      return;
    }

    var Y = SEASON_YEARS[i++];

    seasonStack(Y)
      .reduceRegions({
        collection: wardInfo,
        reducer: ee.Reducer.mean(),
        scale: STATS_SCALE,
        tileScale: 16
      })
      .map(function (f) {
        return f.setGeometry(null).set({
          season_year: Y,
          season: Y + '/' + String(Y + 1).slice(2)
        });
      })
      .evaluate(function (fc, err) {
        if (err || !fc) {
          print('Could not load season ' + Y + ': ' + err);
          next();
          return;
        }

        fc.features.forEach(function (f) {
          rows.push(f.properties);
        });

        print('Loaded season ' + Y + '/' + String(Y + 1).slice(2));
        next();
      });
  };

  print('Loading ward-by-season table one season at a time...');
  next();
};

// ============================ STEP 1: METHODS ================================
if (STEP === 1) {
  print('STEP 1 - Wards in the study area:', wards.size());

  print(
    'STEP 1 - Wards per district:',
    wards.aggregate_histogram('DISTRICT')
  );

  print(
    'STEP 1 - Monthly years:',
    MONTH_YEARS,
    '; complete seasons (Nov Y to Apr Y+1):',
    SEASON_YEARS
  );

  print(
    'STEP 1 - 2026 is incomplete; CHIRPS V3 daily reanalysis currently ends on 31 October 2026.'
  );

  print('STEP 1 - Sentinel-1 orbit pass:', pass);

  print(
    'STEP 1 - DATA: CHIRPS monthly rainfall; ERA5-Land maximum 2 m temperature in degrees Celsius; ' +
    'Sentinel-2 L2A monthly median NDVI, EVI, NDMI, MSI, NIRv and NDRE; ' +
    'Sentinel-1 monthly mean VV, VH in dB and RVI. ' +
    'Optical and radar values are cropland means (ESA WorldCover class 40). ' +
    'Seasons: early = Nov-Jan, peak = Feb-Mar, late = Apr.'
  );

  print('STEP 1 - METHODS:');

  print(
    '1. Anomalies: monthly values are converted to z-scores against the same calendar month of other years.'
  );

  print(
    '2. Correlation: Pearson and Spearman on rainy-season months (Nov-Apr), with rainfall and temperature lags of 0-' +
    MAX_LAG_MONTHS + ' months; confidence intervals use a moving-block bootstrap.'
  );

  print(
    '3. Regression: vegetation anomaly on rainfall in the current month and two preceding months, and current Tmax. ' +
    'Newey-West and AR(1) regression models are used to consider temporal dependence.'
  );

  print(
    '4. Spatial analysis: ward statistics, Moran I, k-means ward classes and ward-season regression.'
  );

  print(
    '5. Informativeness: leave-one-season-out ridge regression estimates how well an unseen season can be predicted.'
  );

  print(
    '6. Interpretation: results are associations and do not prove causation. Consider soils, crop type, planting date and management.'
  );

  Map.centerObject(districts, 8);
  Map.setOptions('SATELLITE');

  Map.addLayer(
    cropMask.selfMask().clip(studyArea),
    {palette: ['f096ff']},
    'Cropland (WorldCover)'
  );

  outlines();

  showTextLegend(
    'Study area and cropland',
    [
      'Pink: cropland, ESA WorldCover 2021 (class 40)',
      'Black: district boundary',
      'White: ward boundary'
    ],
    'Sources: NBS 2022 PHC; ESA WorldCover v200.'
  );
}

// ============================ STEP 2: MONTHLY ANALYSIS =======================
if (STEP === 2) {
  loadMonthly(function (byDistrict) {
    var res = monthlyAnalysis(byDistrict);

    print(
      'SECTION 1 - RELATIONSHIPS between rainfall, temperature and vegetation indices. ' +
      'Pearson correlations are based on monthly anomalies (z-scores) during Nov-Apr.'
    );

    showRows(
      'Correlation at lag 0:',
      res.corr,
      ['district', 'driver', 'response', 'pearson', 'spearman', 'n', 'p_approx']
    );

    showRows(
      'Lagged correlations:',
      res.lags.filter(function (r) {
        return r.best_lag === 'yes' || r.lag_months === 0;
      }),
      [
        'district', 'driver', 'response', 'lag_months',
        'r', 'ci95_low', 'ci95_high', 'n', 'best_lag'
      ]
    );

    DISTRICT_NAMES.forEach(function (d) {
      var MS = byDistrict[d], rows = [];

      for (var i = 0; i < MS.n; i++) {
        rows.push(cleanRow({
          month: dateOf(MS, i),
          rain_z: MS.z.rain[i],
          Tmax_z: MS.z.tmax[i],
          NDVI_z: MS.z.NDVI[i],
          NDMI_z: MS.z.NDMI[i],
          RVI_z: MS.z.RVI[i]
        }));
      }

      var fc = ee.FeatureCollection(
        rows.map(function (r) { return ee.Feature(null, r); })
      );

      saveFig(2, 'anomaly_series_' + d.toLowerCase());

      print(
        ui.Chart.feature.byFeature(
          fc,
          'month',
          ['rain_z', 'Tmax_z', 'NDVI_z', 'NDMI_z', 'RVI_z']
        )
        .setChartType('LineChart')
        .setOptions({
          title: d + ': monthly anomalies of rainfall, Tmax, NDVI, NDMI and RVI',
          vAxis: {title: 'z-score'},
          hAxis: {
            slantedText: true,
            slantedTextAngle: 60,
            showTextEvery: 6
          },
          lineWidth: 1.5
        })
      );

      var pts = [];

      for (var j = 0; j < MS.n; j++) {
        if (MS.group[j] >= 0 &&
            isNum(MS.z.rain[j - 1]) &&
            isNum(MS.z.NDVI[j])) {
          pts.push(cleanRow({
            rain_z_prev_month: MS.z.rain[j - 1],
            NDVI_z: MS.z.NDVI[j]
          }));
        }
      }

      saveFig(2, 'scatter_rain_ndvi_' + d.toLowerCase());

      print(
        ui.Chart.feature.byFeature(
          ee.FeatureCollection(
            pts.map(function (r) { return ee.Feature(null, r); })
          ),
          'rain_z_prev_month',
          ['NDVI_z']
        )
        .setChartType('ScatterChart')
        .setOptions({
          title: d + ': NDVI anomaly vs previous-month rainfall anomaly',
          hAxis: {title: 'Rainfall anomaly (z), one month earlier'},
          vAxis: {title: 'NDVI anomaly (z)'},
          pointSize: 5,
          legend: {position: 'none'},
          trendlines: {
            0: {showR2: true, visibleInLegend: true}
          }
        })
      );
    });

    print(
      'SECTION 2 - RESPONSE OF VEGETATION INDICATORS TO RAINFALL VARIABILITY. ' +
      'Regression uses rainfall in the current month and two previous months, and current Tmax.'
    );

    showRows(
      'Regression summary:',
      res.regSummary,
      [
        'district', 'response', 'model', 'n', 'R2',
        'cumulative_rain_effect', 'tmax_effect',
        'durbin_watson', 'resid_autocorr_lag1', 'ar1_rho'
      ]
    );

    showRows(
      'Regression coefficients:',
      res.reg,
      ['district', 'response', 'model', 'term', 'coef', 'se', 'p_approx', 'n']
    );

    showRows(
      'Season values:',
      res.season,
      [
        'district', 'season', 'season_rain_mm', 'rain_class',
        'tmax_mean', 'NDVI_FebMar', 'NDMI_FebMar',
        'RVI_FebMar', 'VH_FebMar'
      ]
    );

    showRows(
      'Between-season relationships:',
      res.seasonCorr,
      ['district', 'relation', 'n_seasons', 'spearman_rho', 'p_approx']
    );

    print(
      'SECTION 3 - POSSIBLE TEMPERATURE-RELATED VEGETATION STRESS. ' +
      'Hot-dry months have Tmax anomaly above ' + Z_STRESS +
      ' and rainfall anomaly below zero. These are associations, not proof of heat damage.'
    );

    showRows(
      'Hot-dry months vs other months:',
      res.heat,
      [
        'district', 'response', 'n_hot_dry_months', 'n_other_months',
        'median_hot_dry', 'median_other', 'median_difference',
        'mannwhitney_p_approx'
      ]
    );

    showRows(
      'Vegetation anomalies by Tmax class:',
      res.bins,
      [
        'district', 'tmax_class', 'n_months',
        'mean_NDVI_z', 'mean_NDMI_z', 'mean_MSI_z', 'mean_rain_z'
      ]
    );

    showRows(
      'Heat-stress months:',
      res.heatMonths,
      [
        'district', 'month', 'tmax', 'tmax_z', 'rain_mm',
        'rain_z', 'NDVI_z', 'NDMI_z', 'MSI_z'
      ]
    );

    print('SECTION 4 - RADAR vs OPTICAL INDICATORS.');

    showRows(
      'Radar vs optical correlations:',
      res.radar,
      [
        'district', 'radar', 'optical',
        'radar_leads_by_months', 'r', 'n'
      ]
    );

    showRows(
      'Regression of optical anomalies on radar anomalies:',
      res.radarReg,
      [
        'district', 'optical_response', 'radar_predictor',
        'slope', 'se', 'p_approx', 'R2', 'n', 'durbin_watson'
      ]
    );

    print('STEP 2 COMPLETE. STEP 6 exports these tables.');
  });
}

// ---- Monthly district series ------------------------------------------------
var monthFeatures = function (Y) {
  return ee.FeatureCollection(
    ee.List.sequence(1, 12).map(function (m) {
      var start = D(Y, m);
      var end = start.advance(1, 'month');

      var img = ee.Image.cat([
        climateWindow(start, end),
        s2Period(start, end).updateMask(cropMask),
        s1Window(start, end).updateMask(cropMask)
      ]);

      return img.reduceRegions({
        collection: districts,
        reducer: ee.Reducer.mean(),
        scale: STATS_SCALE,
        tileScale: 16
      }).map(function (f) {
        return f.set({year: Y, month: m});
      });
    })
  ).flatten();
};

var loadMonthly = function (onDone) {
  var rows = {Kondoa: [], Bahi: []};
  var i = 0;

  var next = function () {
    if (i >= MONTH_YEARS.length) {
      var byDistrict = {};

      DISTRICT_NAMES.forEach(function (d) {
        byDistrict[d] = buildMonthly(rows[d]);
      });

      print('Monthly data loaded: ' + MONTH_YEARS.length + ' years.');
      onDone(byDistrict, rows);
      return;
    }

    var Y = MONTH_YEARS[i++];

    monthFeatures(Y).evaluate(function (fc, err) {
      if (err || !fc) {
        print('Could not load year ' + Y + ': ' + err);
        next();
        return;
      }

      fc.features.forEach(function (f) {
        rows[f.properties.DISTRICT].push(f.properties);
      });

      print('Loaded ' + Y);
      next();
    });
  };

  print('Loading monthly series one year at a time...');
  next();
};

// ---- Ward-by-season table ---------------------------------------------------
var D2 = function (y, m) {
  return ee.Date.fromYMD(y, m, 1);
};

var windows = function (Y) {
  return {
    early: [
      D2(Y, 11),
      D2(Y + 1, 2)
    ],
    peak: [
      D2(Y + 1, 2),
      D2(Y + 1, 4)
    ],
    late: [
      D2(Y + 1, 4),
      D2(Y + 1, 5)
    ],
    season: [
      D2(Y, 11),
      D2(Y + 1, 5)
    ]
  };
};

var renameBands = function (img, names, suffix) {
  return img.select(names).rename(
    names.map(function (n) { return n + '_' + suffix; })
  );
};

var dryRunMax = function (col) {
  var sorted = col.sort('system:time_start');
  var firstImage = ee.Image(sorted.first());

  var zero = firstImage.select('precipitation')
    .multiply(0)
    .rename('run');

  var first = ee.List([
    zero,
    zero.rename('maxrun')
  ]);

  var res = ee.List(sorted.iterate(function (img, prev) {
    prev = ee.List(prev);

    var run = ee.Image(prev.get(0));
    var maxrun = ee.Image(prev.get(1));

    var dry = ee.Image(img)
      .select('precipitation')
      .lt(DRY_DAY_MM);

    var newRun = run.add(1).multiply(dry).rename('run');

    return ee.List([
      newRun,
      maxrun.max(newRun).rename('maxrun')
    ]);
  }, first));

  return ee.Image(res.get(1)).rename('dry_spell_max');
};

var seasonStack = function (Y) {
  var w = windows(Y);

  var rain = function (win, name) {
    return chirps.filterDate(win[0], win[1])
      .sum()
      .rename(name);
  };

  var tmax = function (win, name) {
    return era.filterDate(win[0], win[1])
      .select('Tmax')
      .mean()
      .rename(name);
  };

  var climate = ee.Image.cat([
    rain(w.early, 'rain_early'),
    rain(w.peak, 'rain_peak'),
    rain(w.late, 'rain_late'),
    rain(w.season, 'rain_season'),
    dryRunMax(chirps.filterDate(w.season[0], w.season[1])),
    tmax(w.early, 'Tmax_early'),
    tmax(w.peak, 'Tmax_peak'),
    tmax(w.season, 'Tmax_season')
  ]);

  var peak = s2Period(w.peak[0], w.peak[1]);
  var early = s2Period(w.early[0], w.early[1]);
  var late = s2Period(w.late[0], w.late[1]);

  var veg = ee.Image.cat([
    renameBands(peak, MON_OPT, 'peak'),
    renameBands(early, ['NDVI', 'NDMI', 'NDRE'], 'early'),
    renameBands(late, ['NDVI'], 'late')
  ]).updateMask(cropMask);

  var radar = ee.Image.cat([
    renameBands(s1Window(w.early[0], w.early[1]), MON_RAD, 'early'),
    renameBands(s1Window(w.peak[0], w.peak[1]), MON_RAD, 'peak')
  ]).updateMask(cropMask);

  return ee.Image.cat([climate, veg, radar]);
};

var loadWardPanel = function (onDone) {
  var rows = [];
  var i = 0;

  var next = function () {
    if (i >= SEASON_YEARS.length) {
      print('Ward panel loaded: ' + rows.length + ' ward-season rows.');
      onDone(rows);
      return;
    }

    var Y = SEASON_YEARS[i++];

    seasonStack(Y)
      .reduceRegions({
        collection: wardInfo,
        reducer: ee.Reducer.mean(),
        scale: STATS_SCALE,
        tileScale: 16
      })
      .map(function (f) {
        return f.setGeometry(null).set({
          season_year: Y,
          season: Y + '/' + String(Y + 1).slice(2)
        });
      })
      .evaluate(function (fc, err) {
        if (err || !fc) {
          print('Could not load season ' + Y + ': ' + err);
          next();
          return;
        }

        fc.features.forEach(function (f) {
          rows.push(f.properties);
        });

        print('Loaded season ' + Y + '/' + String(Y + 1).slice(2));
        next();
      });
  };

  print('Loading ward-by-season table one season at a time...');
  next();
};

// ============================ STEP 1: METHODS ================================
if (STEP === 1) {
  print('STEP 1 - Wards in the study area:', wards.size());

  print(
    'STEP 1 - Wards per district:',
    wards.aggregate_histogram('DISTRICT')
  );

  print(
    'STEP 1 - Monthly years:',
    MONTH_YEARS,
    '; complete seasons (Nov Y to Apr Y+1):',
    SEASON_YEARS
  );

  print(
    'STEP 1 - 2026 is incomplete; CHIRPS V3 daily reanalysis currently ends on 31 October 2026.'
  );

  print('STEP 1 - Sentinel-1 orbit pass:', pass);

  print(
    'STEP 1 - DATA: CHIRPS monthly rainfall; ERA5-Land maximum 2 m temperature in degrees Celsius; ' +
    'Sentinel-2 L2A monthly median NDVI, EVI, NDMI, MSI, NIRv and NDRE; ' +
    'Sentinel-1 monthly mean VV, VH in dB and RVI. ' +
    'Optical and radar values are cropland means (ESA WorldCover class 40). ' +
    'Seasons: early = Nov-Jan, peak = Feb-Mar, late = Apr.'
  );

  print('STEP 1 - METHODS:');

  print(
    '1. Anomalies: monthly values are converted to z-scores against the same calendar month of other years.'
  );

  print(
    '2. Correlation: Pearson and Spearman on rainy-season months (Nov-Apr), with rainfall and temperature lags of 0-' +
    MAX_LAG_MONTHS + ' months; confidence intervals use a moving-block bootstrap.'
  );

  print(
    '3. Regression: vegetation anomaly on rainfall in the current month and two preceding months, and current Tmax. ' +
    'Newey-West and AR(1) regression models are used to consider temporal dependence.'
  );

  print(
    '4. Spatial analysis: ward statistics, Moran I, k-means ward classes and ward-season regression.'
  );

  print(
    '5. Informativeness: leave-one-season-out ridge regression estimates how well an unseen season can be predicted.'
  );

  print(
    '6. Interpretation: results are associations and do not prove causation. Consider soils, crop type, planting date and management.'
  );

  Map.centerObject(districts, 8);
  Map.setOptions('SATELLITE');

  Map.addLayer(
    cropMask.selfMask().clip(studyArea),
    {palette: ['f096ff']},
    'Cropland (WorldCover)'
  );

  outlines();

  showTextLegend(
    'Study area and cropland',
    [
      'Pink: cropland, ESA WorldCover 2021 (class 40)',
      'Black: district boundary',
      'White: ward boundary'
    ],
    'Sources: NBS 2022 PHC; ESA WorldCover v200.'
  );
}

// ============================ STEP 2: MONTHLY ANALYSIS =======================
if (STEP === 2) {
  loadMonthly(function (byDistrict) {
    var res = monthlyAnalysis(byDistrict);

    print(
      'SECTION 1 - RELATIONSHIPS between rainfall, temperature and vegetation indices. ' +
      'Pearson correlations are based on monthly anomalies (z-scores) during Nov-Apr.'
    );

    showRows(
      'Correlation at lag 0:',
      res.corr,
      ['district', 'driver', 'response', 'pearson', 'spearman', 'n', 'p_approx']
    );

    showRows(
      'Lagged correlations:',
      res.lags.filter(function (r) {
        return r.best_lag === 'yes' || r.lag_months === 0;
      }),
      [
        'district', 'driver', 'response', 'lag_months',
        'r', 'ci95_low', 'ci95_high', 'n', 'best_lag'
      ]
    );

    DISTRICT_NAMES.forEach(function (d) {
      var MS = byDistrict[d], rows = [];

      for (var i = 0; i < MS.n; i++) {
        rows.push(cleanRow({
          month: dateOf(MS, i),
          rain_z: MS.z.rain[i],
          Tmax_z: MS.z.tmax[i],
          NDVI_z: MS.z.NDVI[i],
          NDMI_z: MS.z.NDMI[i],
          RVI_z: MS.z.RVI[i]
        }));
      }

      var fc = ee.FeatureCollection(
        rows.map(function (r) { return ee.Feature(null, r); })
      );

      saveFig(2, 'anomaly_series_' + d.toLowerCase());

      print(
        ui.Chart.feature.byFeature(
          fc,
          'month',
          ['rain_z', 'Tmax_z', 'NDVI_z', 'NDMI_z', 'RVI_z']
        )
        .setChartType('LineChart')
        .setOptions({
          title: d + ': monthly anomalies of rainfall, Tmax, NDVI, NDMI and RVI',
          vAxis: {title: 'z-score'},
          hAxis: {
            slantedText: true,
            slantedTextAngle: 60,
            showTextEvery: 6
          },
          lineWidth: 1.5
        })
      );

      var pts = [];

      for (var j = 0; j < MS.n; j++) {
        if (MS.group[j] >= 0 &&
            isNum(MS.z.rain[j - 1]) &&
            isNum(MS.z.NDVI[j])) {
          pts.push(cleanRow({
            rain_z_prev_month: MS.z.rain[j - 1],
            NDVI_z: MS.z.NDVI[j]
          }));
        }
      }

      saveFig(2, 'scatter_rain_ndvi_' + d.toLowerCase());

      print(
        ui.Chart.feature.byFeature(
          ee.FeatureCollection(
            pts.map(function (r) { return ee.Feature(null, r); })
          ),
          'rain_z_prev_month',
          ['NDVI_z']
        )
        .setChartType('ScatterChart')
        .setOptions({
          title: d + ': NDVI anomaly vs previous-month rainfall anomaly',
          hAxis: {title: 'Rainfall anomaly (z), one month earlier'},
          vAxis: {title: 'NDVI anomaly (z)'},
          pointSize: 5,
          legend: {position: 'none'},
          trendlines: {
            0: {showR2: true, visibleInLegend: true}
          }
        })
      );
    });

    print(
      'SECTION 2 - RESPONSE OF VEGETATION INDICATORS TO RAINFALL VARIABILITY. ' +
      'Regression uses rainfall in the current month and two previous months, and current Tmax.'
    );

    showRows(
      'Regression summary:',
      res.regSummary,
      [
        'district', 'response', 'model', 'n', 'R2',
        'cumulative_rain_effect', 'tmax_effect',
        'durbin_watson', 'resid_autocorr_lag1', 'ar1_rho'
      ]
    );

    showRows(
      'Regression coefficients:',
      res.reg,
      ['district', 'response', 'model', 'term', 'coef', 'se', 'p_approx', 'n']
    );

    showRows(
      'Season values:',
      res.season,
      [
        'district', 'season', 'season_rain_mm', 'rain_class',
        'tmax_mean', 'NDVI_FebMar', 'NDMI_FebMar',
        'RVI_FebMar', 'VH_FebMar'
      ]
    );

    showRows(
      'Between-season relationships:',
      res.seasonCorr,
      ['district', 'relation', 'n_seasons', 'spearman_rho', 'p_approx']
    );

    print(
      'SECTION 3 - POSSIBLE TEMPERATURE-RELATED VEGETATION STRESS. ' +
      'Hot-dry months have Tmax anomaly above ' + Z_STRESS +
      ' and rainfall anomaly below zero. These are associations, not proof of heat damage.'
    );

    showRows(
      'Hot-dry months vs other months:',
      res.heat,
      [
        'district', 'response', 'n_hot_dry_months', 'n_other_months',
        'median_hot_dry', 'median_other', 'median_difference',
        'mannwhitney_p_approx'
      ]
    );

    showRows(
      'Vegetation anomalies by Tmax class:',
      res.bins,
      [
        'district', 'tmax_class', 'n_months',
        'mean_NDVI_z', 'mean_NDMI_z', 'mean_MSI_z', 'mean_rain_z'
      ]
    );

    showRows(
      'Heat-stress months:',
      res.heatMonths,
      [
        'district', 'month', 'tmax', 'tmax_z', 'rain_mm',
        'rain_z', 'NDVI_z', 'NDMI_z', 'MSI_z'
      ]
    );

    print('SECTION 4 - RADAR vs OPTICAL INDICATORS.');

    showRows(
      'Radar vs optical correlations:',
      res.radar,
      [
        'district', 'radar', 'optical',
        'radar_leads_by_months', 'r', 'n'
      ]
    );

    showRows(
      'Regression of optical anomalies on radar anomalies:',
      res.radarReg,
      [
        'district', 'optical_response', 'radar_predictor',
        'slope', 'se', 'p_approx', 'R2', 'n', 'durbin_watson'
      ]
    );

    print('STEP 2 COMPLETE. STEP 6 exports these tables.');
  });
}