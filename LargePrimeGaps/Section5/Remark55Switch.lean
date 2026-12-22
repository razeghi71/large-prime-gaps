/-
Copyright (c) 2026 Prime Atlas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prime Atlas (building on Mohammad Razeghi's `LargePrimeGaps`, commit fa5d2ca)
-/
import LargePrimeGaps.Section5.Crossing

/-!
# Remark 5.5: the best switching point (the `∀ᶠ ℓ` answer)

The paper (`paper/paper.tex:970-973`) expects, but does not prove, that the crossing of the
displayed range-III bound `rangeIIIBound ℓ` with the Langevin expression `rangeIVBound ℓ` is the
best switching point, and says it has not shown that `rangeIIIBound ℓ` decreases in `L₂`.

`remark55_best_switch` proves, for all large `ℓ`:
* `rangeIIIBound ℓ` does **not** decrease on all of range III: it strictly increases on
  `[4/3 log ℓ, t*]` and strictly decreases on `[t*, ∞)`, with `4/3 log ℓ < t* ≤ 2 log ℓ < L₂*`;
* the two bounds cross at exactly one `s_c ≥ 4/3 log ℓ` (range IV is below range III on
  `[4/3 log ℓ, s_c)` and above it after `s_c`), and `s_c > L₂*`;
* switching at `s_c` guarantees the value `rangeIIIBound ℓ s_c` at every `L₂ ≥ 4/3 log ℓ`, and
  every other switching point `s ≥ 4/3 log ℓ` gives strictly less at some `L₂ ≥ 4/3 log ℓ`.

The explicit thresholds of the written note (`ℓ ≥ 10^{2.5}`, and `ℓ ≥ 10^{33.2}` for uniqueness)
are not formalized here.

Method: the derivative of `rangeIIIBound ℓ` has the sign of `G = u S − a q`
(`hasDerivAt_rangeIIIBound`), and the ratio `u S/(a q)` strictly decreases in `t`
(`r55_ratio_anti`, without calculus: `√` concavity and `1 + x ≤ eˣ`).
-/

namespace LargePrimeGaps

open Real Filter Topology Set

/-! ### Notation for the range-III bound as a function of `t = L₂` -/

/-- `c = log (20 e²)`. -/
noncomputable def r55c : ℝ := log (20 * exp 2)

/-- `u = 1/K = ℓ e^{-t}`. -/
noncomputable def r55u (ℓ t : ℝ) : ℝ := ℓ / exp t

/-- `v = (2 (t + c)/ℓ)^{1/2}`. -/
noncomputable def r55v (ℓ t : ℝ) : ℝ := √(2 * (t + r55c) / ℓ)

/-- `a = 0.7 − 4/ℓ`. -/
noncomputable def r55a (ℓ : ℝ) : ℝ := 7 / 10 - 4 / ℓ

/-- `q = 4/ℓ + w`, `w = 1/(ℓ v)`. -/
noncomputable def r55q (ℓ t : ℝ) : ℝ := 4 / ℓ + 1 / (ℓ * r55v ℓ t)

/-- `S = 6a + (4t + 5)/ℓ + v + w`. -/
noncomputable def r55S (ℓ t : ℝ) : ℝ :=
  6 * r55a ℓ + (4 * t + 5) / ℓ + r55v ℓ t + 1 / (ℓ * r55v ℓ t)

/-- `D = 6u + 4t/ℓ + 1/ℓ + v`, the denominator of the range-III bound. -/
noncomputable def r55D (ℓ t : ℝ) : ℝ := 6 * r55u ℓ t + (4 * (t / ℓ) + 1 / ℓ + r55v ℓ t)

/-- `G = u S − a q`: the derivative of `rangeIIIBound ℓ` has the sign of `G`. -/
noncomputable def r55G (ℓ t : ℝ) : ℝ := r55u ℓ t * r55S ℓ t - r55a ℓ * r55q ℓ t

/-- `g = ℓ^{4/3}/(log ℓ)^{1/3}`. -/
noncomputable def r55g (ℓ : ℝ) : ℝ := ℓ ^ ((4 : ℝ) / 3) / log ℓ ^ ((1 : ℝ) / 3)

theorem r55c_bounds : 4 < r55c ∧ r55c < 6 := by
  obtain ⟨h1, h2⟩ := log_twenty_exp_two_bounds
  unfold r55c
  exact ⟨lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num)⟩

theorem r55c_pos : 0 < r55c := by linarith [r55c_bounds.1]

theorem r55v_pos {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 ≤ t) : 0 < r55v ℓ t :=
  sqrt_pos.2 (div_pos (by linarith [r55c_pos]) hℓ)

theorem r55v_sq {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 ≤ t) : r55v ℓ t ^ 2 = 2 * (t + r55c) / ℓ :=
  sq_sqrt (div_nonneg (by linarith [r55c_pos]) hℓ.le)

theorem r55q_pos {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 ≤ t) : 0 < r55q ℓ t :=
  add_pos (div_pos (by norm_num) hℓ) (one_div_pos.2 (mul_pos hℓ (r55v_pos hℓ ht)))

theorem r55D_pos {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 ≤ t) : 0 < r55D ℓ t := by
  unfold r55D r55u
  have h1 : 0 < ℓ / exp t := div_pos hℓ (exp_pos t)
  have h2 : 0 ≤ t / ℓ := div_nonneg ht hℓ.le
  have h3 : 0 < 1 / ℓ := one_div_pos.2 hℓ
  have h4 := r55v_pos hℓ ht
  linarith

theorem r55g_pos {ℓ : ℝ} (hℓ : 1 < ℓ) : 0 < r55g ℓ :=
  div_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (log_pos hℓ) _)

/-- `ℓ v ≥ A` whenever `A² ≤ 8ℓ` (`(ℓ v)² = 2ℓ (t + c) ≥ 8ℓ`). -/
theorem r55_lv_ge {ℓ t A : ℝ} (hℓ : 0 < ℓ) (ht : 0 ≤ t) (_hA : 0 ≤ A) (hAℓ : A ^ 2 ≤ 8 * ℓ) :
    A ≤ ℓ * r55v ℓ t := by
  have hv0 := r55v_pos hℓ ht
  have hsq : (ℓ * r55v ℓ t) ^ 2 = ℓ * (2 * (t + r55c)) := by
    rw [mul_pow, r55v_sq hℓ ht, pow_two, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hℓ.ne']
  have h8 : A ^ 2 ≤ (ℓ * r55v ℓ t) ^ 2 := by
    rw [hsq]; nlinarith [mul_pos hℓ (sub_pos.2 r55c_bounds.1), mul_nonneg hℓ.le ht]
  nlinarith [mul_pos hℓ hv0]

/-- The range-III bound in the notation above. -/
theorem rangeIIIBound_eq_r55 (ℓ t : ℝ) :
    rangeIIIBound ℓ t = (r55a ℓ - r55u ℓ t) * ℓ / (r55D ℓ t * log 4) / r55g ℓ := by
  unfold rangeIIIBound r55D r55a r55u r55v r55c r55g
  ring

/-! ### The derivative of the range-III bound -/

/-- `d/dt rangeIIIBound ℓ t = ℓ G log 4/((D log 4)² g)`. -/
theorem hasDerivAt_rangeIIIBound {ℓ t : ℝ} (hℓ : 1 < ℓ) (ht : 0 ≤ t) :
    HasDerivAt (rangeIIIBound ℓ)
      (ℓ * r55G ℓ t * log 4 / (r55D ℓ t * log 4) ^ 2 / r55g ℓ) t := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have hx : 0 < 2 * (t + r55c) / ℓ := div_pos (by linarith [r55c_pos]) hℓ0
  have hv0 : 0 < r55v ℓ t := r55v_pos hℓ0 ht
  have hvne : r55v ℓ t ≠ 0 := hv0.ne'
  have hL4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hg := r55g_pos hℓ
  have hD := r55D_pos hℓ0 ht
  have hne : r55D ℓ t * log 4 ≠ 0 := (mul_pos hD hL4).ne'
  have hu : HasDerivAt (fun y => r55u ℓ y) (-(r55u ℓ t)) t := by
    unfold r55u
    have h := (hasDerivAt_const t ℓ).fun_div (Real.hasDerivAt_exp t) (exp_pos t).ne'
    convert h using 1
    field_simp
    ring
  have hv : HasDerivAt (fun y => r55v ℓ y) (2 * 1 / ℓ / (2 * r55v ℓ t)) t := by
    unfold r55v
    exact ((((hasDerivAt_id' (x := t)).add_const r55c).const_mul 2).div_const ℓ).sqrt hx.ne'
  have hDf : HasDerivAt (fun y => r55D ℓ y)
      (6 * -(r55u ℓ t) + (4 * (1 / ℓ) + 2 * 1 / ℓ / (2 * r55v ℓ t))) t := by
    unfold r55D
    exact (hu.const_mul 6).fun_add
      ((((hasDerivAt_id' (x := t)).div_const ℓ).const_mul 4).add_const (1 / ℓ) |>.fun_add hv)
  have h := (((hu.const_sub (r55a ℓ)).mul_const ℓ).fun_div (hDf.mul_const (log 4)) hne).div_const
    (r55g ℓ)
  rw [show rangeIIIBound ℓ = fun y => (r55a ℓ - r55u ℓ y) * ℓ / (r55D ℓ y * log 4) / r55g ℓ from
    funext (rangeIIIBound_eq_r55 ℓ)]
  convert h using 1
  rw [div_left_inj₀ hg.ne', div_left_inj₀ (pow_pos (mul_pos hD hL4) 2).ne']
  unfold r55G r55S r55q r55D
  field_simp
  ring

/-- The derivative of `rangeIIIBound ℓ` has the sign of `G`. -/
theorem r55_deriv_sign {ℓ t : ℝ} (hℓ : 1 < ℓ) (ht : 0 ≤ t) :
    (0 < r55G ℓ t → 0 < deriv (rangeIIIBound ℓ) t) ∧
      (r55G ℓ t < 0 → deriv (rangeIIIBound ℓ) t < 0) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hL4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hg := r55g_pos hℓ
  have hD2 : 0 < (r55D ℓ t * log 4) ^ 2 := pow_pos (mul_pos (r55D_pos hℓ0 ht) hL4) 2
  rw [(hasDerivAt_rangeIIIBound hℓ ht).deriv]
  refine ⟨fun hG => ?_, fun hG => ?_⟩
  · exact div_pos (div_pos (mul_pos (mul_pos hℓ0 hG) hL4) hD2) hg
  · exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hℓ0 hG) hL4) hD2) hg

/-! ### `u S/(a q)` strictly decreases -/

/-- Algebraic core: with `Δ = t' − t > 0`, `S(t') q(t) < e^Δ S(t) q(t')`. -/
theorem r55_core {ℓ c t t' v v' : ℝ} (hℓ : 20 ≤ ℓ) (hc : 2 ≤ c) (ht : 0 ≤ t) (htt : t < t')
    (hv : 0 < v) (hv' : 0 < v') (hv2 : v ^ 2 = 2 * (t + c) / ℓ)
    (hv2' : v' ^ 2 = 2 * (t' + c) / ℓ) :
    (6 * (7 / 10 - 4 / ℓ) + (4 * t' + 5) / ℓ + v' + 1 / (ℓ * v')) * (4 / ℓ + 1 / (ℓ * v)) <
      exp (t' - t) * ((6 * (7 / 10 - 4 / ℓ) + (4 * t + 5) / ℓ + v + 1 / (ℓ * v)) *
        (4 / ℓ + 1 / (ℓ * v'))) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have hlv : ℓ * v ^ 2 = 2 * (t + c) := by
    rw [hv2, mul_div_assoc', mul_div_cancel_left₀ _ hℓne]
  have hlv' : ℓ * v' ^ 2 = 2 * (t' + c) := by
    rw [hv2', mul_div_assoc', mul_div_cancel_left₀ _ hℓne]
  set Δ := t' - t with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; linarith
  -- `v ≤ v'`
  have hvv : v ≤ v' := by nlinarith [mul_pos hℓ0 (add_pos hv hv')]
  -- `v' − v ≤ Δ/(ℓ v)`
  have hdiff : (v' - v) * (ℓ * v) ≤ Δ := by
    nlinarith [mul_nonneg hℓ0.le (sq_nonneg (v' - v))]
  -- `v' ≤ v (1 + Δ/4)`
  have hv'le : v' ≤ v * (1 + Δ / 4) := by
    have hsq : ℓ * v' ^ 2 ≤ ℓ * (v * (1 + Δ / 4)) ^ 2 := by
      have e : ℓ * (v * (1 + Δ / 4)) ^ 2 = 2 * (t + c) * (1 + Δ / 4) ^ 2 := by
        rw [mul_pow, ← mul_assoc, hlv]
      rw [e, hlv']
      nlinarith [mul_nonneg hΔ.le (by linarith : (0 : ℝ) ≤ t + c - 2),
        mul_nonneg (by linarith : (0 : ℝ) ≤ t + c) (sq_nonneg Δ)]
    have hpos : 0 < v * (1 + Δ / 4) := mul_pos hv (by linarith)
    nlinarith [mul_pos hℓ0 (add_pos hv' hpos)]
  -- `ℓ v ≥ 2`
  have hlvsq : 80 ≤ (ℓ * v) ^ 2 := by
    have e : (ℓ * v) ^ 2 = ℓ * (ℓ * v ^ 2) := by ring
    rw [e, hlv]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ℓ - 20) (by linarith : (0 : ℝ) ≤ t + c - 2)]
  have hlv2 : 2 ≤ ℓ * v := by nlinarith [mul_pos hℓ0 hv]
  have hw : 1 / (ℓ * v') ≤ 1 / (ℓ * v) :=
    one_div_le_one_div_of_le (mul_pos hℓ0 hv) (mul_le_mul_of_nonneg_left hvv hℓ0.le)
  have hw2 : 1 / (ℓ * v) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hlv2
  have h4l : 4 / ℓ ≤ 1 / 5 := by rw [div_le_iff₀ hℓ0]; linarith
  have h4l0 : 0 < 4 / ℓ := div_pos (by norm_num) hℓ0
  have hw0 : 0 < 1 / (ℓ * v) := one_div_pos.2 (mul_pos hℓ0 hv)
  have hw0' : 0 < 1 / (ℓ * v') := one_div_pos.2 (mul_pos hℓ0 hv')
  have h45 : 0 ≤ (4 * t + 5) / ℓ := div_nonneg (by linarith) hℓ0.le
  have hS3 : 3 ≤ 6 * (7 / 10 - 4 / ℓ) + (4 * t + 5) / ℓ + v + 1 / (ℓ * v) := by
    linarith
  set S := 6 * (7 / 10 - 4 / ℓ) + (4 * t + 5) / ℓ + v + 1 / (ℓ * v) with hS
  set S' := 6 * (7 / 10 - 4 / ℓ) + (4 * t' + 5) / ℓ + v' + 1 / (ℓ * v') with hS'
  set q := 4 / ℓ + 1 / (ℓ * v) with hq
  set q' := 4 / ℓ + 1 / (ℓ * v') with hq'
  -- `S(t') ≤ S(t) + Δ q(t)`
  have hS'le : S' ≤ S + Δ * q := by
    have e1 : (4 * t' + 5) / ℓ = (4 * t + 5) / ℓ + Δ * (4 / ℓ) := by rw [hΔdef]; ring
    have e2 : v' - v ≤ Δ * (1 / (ℓ * v)) := by
      rw [mul_one_div, le_div_iff₀ (mul_pos hℓ0 hv)]; exact hdiff
    have e3 : Δ * q = Δ * (4 / ℓ) + Δ * (1 / (ℓ * v)) := by rw [hq]; ring
    rw [hS', hS, e3, e1]
    linarith
  have hqS : 3 * q ≤ S := by rw [hq]; linarith
  have hS'le2 : S' ≤ S * (1 + Δ / 3) := by
    nlinarith [mul_le_mul_of_nonneg_left hqS hΔ.le]
  -- `q(t) ≤ q(t') (1 + Δ/4)`
  have hqq : q ≤ q' * (1 + Δ / 4) := by
    have h1 : 1 / (ℓ * v) ≤ 1 / (ℓ * v') * (1 + Δ / 4) := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (mul_pos hℓ0 hv) (mul_pos hℓ0 hv')]
      nlinarith [mul_le_mul_of_nonneg_left hv'le hℓ0.le]
    have h2 : 4 / ℓ ≤ 4 / ℓ * (1 + Δ / 4) := le_mul_of_one_le_right h4l0.le (by linarith)
    rw [hq, hq']
    calc 4 / ℓ + 1 / (ℓ * v) ≤ 4 / ℓ * (1 + Δ / 4) + 1 / (ℓ * v') * (1 + Δ / 4) :=
          add_le_add h2 h1
      _ = (4 / ℓ + 1 / (ℓ * v')) * (1 + Δ / 4) := by ring
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq0' : 0 < q' := by rw [hq']; linarith
  have hS0 : 0 < S := by linarith
  have hexp : (1 + Δ / 3) * (1 + Δ / 4) < exp Δ := by
    have h1 := add_one_le_exp (Δ / 3)
    have h2 := add_one_le_exp (Δ / 4)
    have h3 : exp (Δ / 3) * exp (Δ / 4) < exp Δ := by
      rw [← Real.exp_add]; exact Real.exp_lt_exp.2 (by linarith)
    calc (1 + Δ / 3) * (1 + Δ / 4) ≤ exp (Δ / 3) * exp (Δ / 4) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (exp_pos _).le
      _ < exp Δ := h3
  calc S' * q ≤ (S * (1 + Δ / 3)) * (q' * (1 + Δ / 4)) :=
        mul_le_mul hS'le2 hqq hq0.le (mul_nonneg hS0.le (by linarith))
    _ = S * q' * ((1 + Δ / 3) * (1 + Δ / 4)) := by ring
    _ < S * q' * exp Δ := mul_lt_mul_of_pos_left hexp (mul_pos hS0 hq0')
    _ = exp Δ * (S * q') := by ring

/-- `u S/(a q)` strictly decreases: `u(t') S(t') q(t) < u(t) S(t) q(t')` for `0 ≤ t < t'`. -/
theorem r55_ratio_anti {ℓ t t' : ℝ} (hℓ : 20 ≤ ℓ) (ht : 0 ≤ t) (htt : t < t') :
    r55u ℓ t' * r55S ℓ t' * r55q ℓ t < r55u ℓ t * r55S ℓ t * r55q ℓ t' := by
  have hℓ0 : 0 < ℓ := by linarith
  have ht' : 0 ≤ t' := by linarith
  have hcore := r55_core (c := r55c) (v := r55v ℓ t) (v' := r55v ℓ t') hℓ
    (by linarith [r55c_bounds.1]) ht htt (r55v_pos hℓ0 ht) (r55v_pos hℓ0 ht') (r55v_sq hℓ0 ht)
    (r55v_sq hℓ0 ht')
  have he : exp t' = exp t * exp (t' - t) := by rw [← Real.exp_add]; congr 1; ring
  have hu : r55u ℓ t' * exp (t' - t) = r55u ℓ t := by
    unfold r55u
    rw [he, div_mul_eq_mul_div, div_eq_div_iff (mul_pos (exp_pos t) (exp_pos _)).ne'
      (exp_pos t).ne']
    ring
  have hu0 : 0 < r55u ℓ t' := div_pos hℓ0 (exp_pos _)
  unfold r55S r55q r55a
  calc r55u ℓ t' * (6 * (7 / 10 - 4 / ℓ) + (4 * t' + 5) / ℓ + r55v ℓ t' +
          1 / (ℓ * r55v ℓ t')) * (4 / ℓ + 1 / (ℓ * r55v ℓ t))
      = r55u ℓ t' * ((6 * (7 / 10 - 4 / ℓ) + (4 * t' + 5) / ℓ + r55v ℓ t' +
          1 / (ℓ * r55v ℓ t')) * (4 / ℓ + 1 / (ℓ * r55v ℓ t))) := by ring
    _ < r55u ℓ t' * (exp (t' - t) * ((6 * (7 / 10 - 4 / ℓ) + (4 * t + 5) / ℓ + r55v ℓ t +
          1 / (ℓ * r55v ℓ t)) * (4 / ℓ + 1 / (ℓ * r55v ℓ t')))) :=
        mul_lt_mul_of_pos_left hcore hu0
    _ = r55u ℓ t * (6 * (7 / 10 - 4 / ℓ) + (4 * t + 5) / ℓ + r55v ℓ t +
          1 / (ℓ * r55v ℓ t)) * (4 / ℓ + 1 / (ℓ * r55v ℓ t')) := by rw [← hu]; ring

/-- Once `G ≤ 0`, `G` stays negative. -/
theorem r55G_neg_of_nonpos {ℓ t t' : ℝ} (hℓ : 20 ≤ ℓ) (ht : 0 ≤ t) (htt : t < t')
    (hG : r55G ℓ t ≤ 0) : r55G ℓ t' < 0 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hanti := r55_ratio_anti hℓ ht htt
  have hq := r55q_pos hℓ0 ht
  have hq' := r55q_pos hℓ0 (ht.trans htt.le)
  unfold r55G at hG ⊢
  have h1 : r55u ℓ t * r55S ℓ t * r55q ℓ t' ≤ r55a ℓ * r55q ℓ t * r55q ℓ t' :=
    mul_le_mul_of_nonneg_right (sub_nonpos.1 hG) hq'.le
  by_contra hcon
  push Not at hcon
  have h2 : r55a ℓ * r55q ℓ t' * r55q ℓ t ≤ r55u ℓ t' * r55S ℓ t' * r55q ℓ t :=
    mul_le_mul_of_nonneg_right (sub_nonneg.1 hcon) hq.le
  linarith

/-- If `G(t') ≥ 0` then `G > 0` before `t'`. -/
theorem r55G_pos_of_nonneg {ℓ t t' : ℝ} (hℓ : 20 ≤ ℓ) (ht : 0 ≤ t) (htt : t < t')
    (hG : 0 ≤ r55G ℓ t') : 0 < r55G ℓ t := by
  by_contra h
  push Not at h
  have := r55G_neg_of_nonpos hℓ ht htt h
  linarith

/-! ### Unimodality of the range-III bound -/

/-- If `G > 0` at `4/3 log ℓ + 1` and `G < 0` at `2 log ℓ`, the range-III bound strictly increases
on `[4/3 log ℓ, t*]` and strictly decreases on `[t*, ∞)`, with `4/3 log ℓ < t* ≤ 2 log ℓ`. -/
theorem r55_unimodal {ℓ : ℝ} (hℓ : 20 ≤ ℓ) (_hts : 0 ≤ 4 / 3 * log ℓ)
    (h43 : 4 / 3 * log ℓ + 1 ≤ 2 * log ℓ)
    (hG1 : 0 < r55G ℓ (4 / 3 * log ℓ + 1)) (hG2 : r55G ℓ (2 * log ℓ) < 0) :
    ∃ tstar, 4 / 3 * log ℓ < tstar ∧ tstar ≤ 2 * log ℓ ∧
      StrictMonoOn (rangeIIIBound ℓ) (Icc (4 / 3 * log ℓ) tstar) ∧
      StrictAntiOn (rangeIIIBound ℓ) (Ici tstar) := by
  have hℓ1 : 1 < ℓ := by linarith
  set ts := 4 / 3 * log ℓ with hts_def
  set t1 := 2 * log ℓ with ht1_def
  obtain ⟨P, hP⟩ : ∃ P : Set ℝ, P = {t | t ∈ Icc ts t1 ∧ 0 < r55G ℓ t} := ⟨_, rfl⟩
  have hPm : ∀ t, t ∈ P ↔ t ∈ Icc ts t1 ∧ 0 < r55G ℓ t := fun t => by
    rw [hP, Set.mem_ofPred_eq]
  have hmem : ts + 1 ∈ P := (hPm _).2 ⟨⟨by linarith, h43⟩, hG1⟩
  have hne : P.Nonempty := ⟨_, hmem⟩
  have hbdd : BddAbove P := ⟨t1, fun t ht => ((hPm t).1 ht).1.2⟩
  have hlow : ts + 1 ≤ sSup P := le_csSup hbdd hmem
  refine ⟨sSup P, by linarith, csSup_le hne fun t ht => ((hPm t).1 ht).1.2, ?_, ?_⟩
  · have hpos : ∀ t, ts ≤ t → t < sSup P → 0 < r55G ℓ t := by
      intro t ht1 ht2
      obtain ⟨s, hs, hts'⟩ := exists_lt_of_lt_csSup hne ht2
      exact r55G_pos_of_nonneg hℓ (by linarith) hts' ((hPm s).1 hs).2.le
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      exact (hasDerivAt_rangeIIIBound hℓ1 (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (r55_deriv_sign hℓ1 (by linarith [hx.1])).1 (hpos x hx.1.le hx.2)
  · have hneg : ∀ t, sSup P < t → r55G ℓ t < 0 := by
      intro t ht
      by_contra hcon
      push Not at hcon
      rcases le_or_gt t t1 with htt1 | htt1
      · have hsP : (sSup P + t) / 2 ∈ P := by
          refine (hPm _).2 ⟨⟨by linarith, by linarith⟩, ?_⟩
          exact r55G_pos_of_nonneg hℓ (by linarith) (by linarith) hcon
        have := le_csSup hbdd hsP
        linarith
      · have := r55G_pos_of_nonneg hℓ (by linarith) htt1 hcon
        linarith
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · intro x hx
      have hx' : sSup P ≤ x := hx
      exact (hasDerivAt_rangeIIIBound hℓ1 (by linarith)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : sSup P < x := hx
      exact (r55_deriv_sign hℓ1 (by linarith)).2 (hneg x hx')

/-! ### The Langevin expression -/

/-- `rangeIVBound ℓ` strictly increases on `[e, ∞)`. -/
theorem rangeIVBound_strictMonoOn {ℓ : ℝ} (hℓ : 1 < ℓ) :
    StrictMonoOn (rangeIVBound ℓ) (Ici (exp 1)) := by
  intro a ha b hb hab
  have ha' : exp 1 ≤ a := ha
  have ha0 : 0 < a := (exp_pos 1).trans_le ha'
  have hb0 : 0 < b := ha0.trans hab
  have hla : 1 ≤ log a := by rw [Real.le_log_iff_exp_le ha0]; exact ha'
  have hlb : 0 < log b := by linarith [log_lt_log ha0 hab]
  have hlog : log (b / a) < b / a - 1 :=
    log_lt_sub_one_of_pos (div_pos hb0 ha0) (fun h => hab.ne' ((div_eq_one_iff_eq ha0.ne').1 h))
  rw [Real.log_div hb0.ne' ha0.ne'] at hlog
  have h2 : a * (b / a - 1) = b - a := by
    rw [mul_sub, mul_one, mul_div_assoc', mul_div_cancel_left₀ b ha0.ne']
  have h3 : a * (log b - log a) < b - a := by
    rw [← h2]; exact mul_lt_mul_of_pos_left hlog ha0
  have key : a * log b < b * log a := by
    nlinarith [mul_le_mul_of_nonneg_left hla (by linarith : (0 : ℝ) ≤ b - a)]
  have hℓ0 : 0 < ℓ := by linarith
  have hg : 0 < ℓ ^ ((4 : ℝ) / 3) / log ℓ ^ ((1 : ℝ) / 3) := r55g_pos hℓ
  unfold rangeIVBound
  apply div_lt_div_of_pos_right _ hg
  rw [div_lt_div_iff₀ (by linarith) hlb]
  have hk : 0 < 1 / 18.01 * ℓ := mul_pos (by norm_num) hℓ0
  nlinarith [mul_lt_mul_of_pos_left key hk]

theorem rangeIVBound_continuousAt {ℓ t : ℝ} (ht : 1 < t) :
    ContinuousAt (rangeIVBound ℓ) t := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog : log t ≠ 0 := (log_pos ht).ne'
  have h := (((hasDerivAt_id' (x := t)).const_mul (1 / 18.01 * ℓ)).fun_div
    (Real.hasDerivAt_log ht0.ne') hlog).div_const (r55g ℓ)
  exact h.continuousAt

/-! ### What holds for all large `ℓ` -/

/-- The explicit facts used by `remark55_best_switch`, from `log ℓ ≥ 6`,
`(log ℓ/3) e^{-log ℓ/3} ≤ 10⁻⁴` and `(log ℓ)^{1/3} ≥ 28`. -/
theorem r55_facts_of {ℓ : ℝ} (hℓ0 : 0 < ℓ) (h6 : 6 ≤ log ℓ)
    (hp : log ℓ / 3 * exp (-(log ℓ / 3)) ≤ 1 / 10000) (hs : 28 ≤ log ℓ ^ ((1 : ℝ) / 3)) :
    20 ≤ ℓ ∧ 0 < r55G ℓ (4 / 3 * log ℓ + 1) ∧ r55G ℓ (2 * log ℓ) < 0 ∧
      4 / 3 * log ℓ + 1 ≤ 2 * log ℓ ∧ exp 1 ≤ 4 / 3 * log ℓ ∧
      2 * log ℓ < logLogSwitch ℓ ∧ 1 ≤ rangeIIIBound ℓ (4 / 3 * log ℓ) := by
  obtain ⟨hc4, hc6⟩ := r55c_bounds
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have hlogℓ : exp (log ℓ) = ℓ := exp_log hℓ0
  have hLdef : logLogSwitch ℓ = ℓ ^ ((1 : ℝ) / 3) * log ℓ ^ ((2 : ℝ) / 3) := rfl
  have hgdef : r55g ℓ = ℓ ^ ((4 : ℝ) / 3) / log ℓ ^ ((1 : ℝ) / 3) := rfl
  have h13 : ℓ ^ ((1 : ℝ) / 3) = exp (log ℓ / 3) := by
    rw [rpow_def_of_pos hℓ0]; congr 1; ring
  have h43' : ℓ ^ ((4 : ℝ) / 3) = exp (log ℓ / 3) ^ 4 := by
    rw [rpow_def_of_pos hℓ0, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hLdef, h13]
  rw [h43'] at hgdef
  generalize hy : log ℓ = y at h6 hp hs hlogℓ hgdef ⊢
  have hy0 : 0 < y := by linarith
  obtain ⟨A, hA⟩ : ∃ A, exp (y / 3) = A := ⟨_, rfl⟩
  rw [hA] at hgdef
  have hA0 : 0 < A := by rw [← hA]; exact exp_pos _
  have hAne : A ≠ 0 := hA0.ne'
  have hEA : exp (-(y / 3)) = 1 / A := by rw [Real.exp_neg, hA, one_div]
  rw [hEA, mul_one_div, div_le_iff₀ hA0] at hp
  have hyA : y ≤ 3 * A / 10000 := by linarith
  have hA20 : 20000 ≤ A := by linarith
  have e3 : exp (y / 3) * exp (y / 3) * exp (y / 3) = exp y := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hℓA : ℓ = A ^ 3 := by rw [← hlogℓ, ← e3, hA]; ring
  have hA2 : 20000 * A ≤ A ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hA20 hA0.le]
  have hA3 : 20000 * A ^ 2 ≤ A ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hA20 (sq_nonneg A)]
  have hℓ20 : 20 ≤ ℓ := by rw [hℓA]; linarith only [hA2, hA3, hA20]
  have h4l : 4 / ℓ ≤ 1 / 20 := by
    rw [div_le_div_iff₀ hℓ0 (by norm_num), hℓA]; linarith only [hA2, hA3, hA20]
  have ha1 : 13 / 20 ≤ r55a ℓ := by unfold r55a; linarith
  have ha2 : r55a ℓ ≤ 7 / 10 := by
    unfold r55a; have : 0 < 4 / ℓ := div_pos (by norm_num) hℓ0; linarith
  have hiA : 1 / A ≤ 1 / 20000 := one_div_le_one_div_of_le (by norm_num) hA20
  have he3 : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  have he0 : 0 < exp 1 := exp_pos 1
  refine ⟨hℓ20, ?_, ?_, by linarith, by linarith, ?_, ?_⟩
  · -- `G > 0` at `4/3 y + 1`
    have ht0 : (0 : ℝ) ≤ 4 / 3 * y + 1 := by linarith
    have e4 : exp (y / 3) * exp (y / 3) * exp (y / 3) * exp (y / 3) * exp 1 =
        exp (4 / 3 * y + 1) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hu1 : r55u ℓ (4 / 3 * y + 1) = 1 / (A * exp 1) := by
      unfold r55u
      rw [← e4, hA, hℓA, div_eq_div_iff
        (mul_pos (mul_pos (mul_pos (mul_pos hA0 hA0) hA0) hA0) he0).ne' (mul_pos hA0 he0).ne']
      ring
    have hv1 : A ≤ ℓ * r55v ℓ (4 / 3 * y + 1) :=
      r55_lv_ge hℓ0 ht0 hA0.le (by rw [hℓA]; nlinarith only [hA3, sq_nonneg A])
    have hq1 : r55q ℓ (4 / 3 * y + 1) ≤ 2 / A := by
      unfold r55q
      have h1 : 1 / (ℓ * r55v ℓ (4 / 3 * y + 1)) ≤ 1 / A := one_div_le_one_div_of_le hA0 hv1
      have h2 : 4 / ℓ ≤ 1 / A := by
        rw [div_le_div_iff₀ hℓ0 hA0, hℓA]; nlinarith only [hA2, hA3, hA20]
      have h3 : 2 / A = 1 / A + 1 / A := by ring
      linarith
    have h6u : 2 / A < 6 * r55u ℓ (4 / 3 * y + 1) := by
      rw [hu1, show 6 * (1 / (A * exp 1)) = 6 / (A * exp 1) by ring,
        div_lt_div_iff₀ hA0 (mul_pos hA0 he0)]
      nlinarith only [mul_pos hA0 (by linarith : (0 : ℝ) < 3 - exp 1)]
    have hS1 : 6 * r55a ℓ ≤ r55S ℓ (4 / 3 * y + 1) := by
      unfold r55S
      have h1 : 0 ≤ (4 * (4 / 3 * y + 1) + 5) / ℓ := div_nonneg (by linarith) hℓ0.le
      have h2 := r55v_pos hℓ0 ht0
      have h3 : 0 < 1 / (ℓ * r55v ℓ (4 / 3 * y + 1)) := one_div_pos.2 (mul_pos hℓ0 h2)
      linarith
    have hu0 : 0 < r55u ℓ (4 / 3 * y + 1) := div_pos hℓ0 (exp_pos _)
    unfold r55G
    have h1 := mul_le_mul_of_nonneg_left hS1 hu0.le
    have h2 : r55a ℓ * r55q ℓ (4 / 3 * y + 1) < r55a ℓ * (6 * r55u ℓ (4 / 3 * y + 1)) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith only [h1, h2]
  · -- `G < 0` at `2y`
    have ht0 : (0 : ℝ) ≤ 2 * y := by linarith
    have he2 : exp (2 * y) = ℓ ^ 2 := by
      rw [show 2 * y = y + y by ring, Real.exp_add, hlogℓ]; ring
    have hu2 : r55u ℓ (2 * y) = 1 / ℓ := by
      unfold r55u
      rw [he2, div_eq_div_iff (pow_pos hℓ0 2).ne' hℓne]; ring
    have hv0 := r55v_pos hℓ0 ht0
    have hvne : r55v ℓ (2 * y) ≠ 0 := hv0.ne'
    have hvsmall : r55v ℓ (2 * y) ^ 2 ≤ 1 / 100 := by
      rw [r55v_sq hℓ0 ht0, div_le_div_iff₀ hℓ0 (by norm_num), hℓA]
      linarith only [hyA, hc6, hA2, hA3, hA20]
    have hvle : r55v ℓ (2 * y) ≤ 1 / 10 := by nlinarith only [hvsmall, hv0]
    have hlv : 2 ≤ ℓ * r55v ℓ (2 * y) := r55_lv_ge hℓ0 ht0 (by norm_num) (by linarith)
    have hw : 1 / (ℓ * r55v ℓ (2 * y)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hlv
    have hlin : (4 * (2 * y) + 5) / ℓ ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hℓ0 (by norm_num), hℓA]; linarith only [hyA, hA2, hA3, hA20]
    have hav : 10 * r55a ℓ ≤ r55a ℓ / r55v ℓ (2 * y) := by
      rw [le_div_iff₀ hv0]
      nlinarith only [mul_le_mul_of_nonneg_left hvle (by linarith : (0 : ℝ) ≤ r55a ℓ)]
    have e : r55G ℓ (2 * y) = (r55S ℓ (2 * y) - 4 * r55a ℓ - r55a ℓ / r55v ℓ (2 * y)) / ℓ := by
      unfold r55G r55q
      rw [hu2]
      field_simp
      ring
    rw [e]
    refine div_neg_of_neg_of_pos ?_ hℓ0
    unfold r55S
    linarith only [hav, ha1, hlin, hvle, hw]
  · -- `2y < L₂*`
    have hy13 : y ^ ((1 : ℝ) / 3) ≤ y := by
      have := rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ y)
        (by norm_num : (1 : ℝ) / 3 ≤ 1)
      rwa [rpow_one] at this
    have hysplit : y ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3) = y := by
      rw [← rpow_add hy0]; norm_num
    have hy23 : 0 < y ^ ((2 : ℝ) / 3) := rpow_pos_of_pos hy0 _
    have hlt : 2 * y ^ ((1 : ℝ) / 3) < A := by linarith only [hyA, hy13, hA20]
    rw [hA]
    nlinarith only [mul_pos (sub_pos.2 hlt) hy23, hysplit]
  · -- `rangeIIIBound ℓ (4/3 y) ≥ 1`
    have ht0 : (0 : ℝ) ≤ 4 / 3 * y := by linarith
    have he43 : exp (y / 3) * exp (y / 3) * exp (y / 3) * exp (y / 3) = exp (4 / 3 * y) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hus : r55u ℓ (4 / 3 * y) = 1 / A := by
      unfold r55u
      rw [← he43, hA, hℓA, div_eq_div_iff
        (mul_pos (mul_pos (mul_pos hA0 hA0) hA0) hA0).ne' hAne]
      ring
    have hs0 : 0 < y ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hy0 _
    have hL4 : log (4 : ℝ) < 7 / 5 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
      linarith [log_two_lt_d9]
    have hL40 : 0 < log (4 : ℝ) := log_pos (by norm_num)
    have hX : (4 * (4 / 3 * y / ℓ) + 1 / ℓ) * A ≤ 1 / 10 := by
      have e1 : (4 * (4 / 3 * y / ℓ) + 1 / ℓ) * A = (16 / 3 * y + 1) * A / ℓ := by ring
      rw [e1, div_le_div_iff₀ hℓ0 (by norm_num), hℓA]
      nlinarith only [mul_le_mul_of_nonneg_left hyA hA0.le, hA2, hA3, hA20]
    have hvA : r55v ℓ (4 / 3 * y) * A ≤ 1 / 10 := by
      have hsq : (r55v ℓ (4 / 3 * y) * A) ^ 2 ≤ 1 / 100 := by
        rw [mul_pow, r55v_sq hℓ0 ht0, div_mul_eq_mul_div, div_le_div_iff₀ hℓ0 (by norm_num),
          hℓA]
        nlinarith only [mul_le_mul_of_nonneg_left hyA (sq_nonneg A),
          mul_le_mul_of_nonneg_right hc6.le (sq_nonneg A), hA3, sq_nonneg A]
      nlinarith only [hsq, mul_pos (r55v_pos hℓ0 ht0) hA0]
    have hDs : r55D ℓ (4 / 3 * y) * A ≤ 31 / 5 := by
      unfold r55D
      rw [hus]
      have e : (6 * (1 / A) + (4 * (4 / 3 * y / ℓ) + 1 / ℓ + r55v ℓ (4 / 3 * y))) * A =
          6 * (1 / A) * A + (4 * (4 / 3 * y / ℓ) + 1 / ℓ) * A + r55v ℓ (4 / 3 * y) * A := by
        ring
      have e6 : 6 * (1 / A) * A = 6 := by rw [mul_assoc, one_div_mul_cancel hAne, mul_one]
      rw [e, e6]
      linarith only [hX, hvA]
    have has : 3 / 5 ≤ r55a ℓ - 1 / A := by linarith only [ha1, hiA]
    have hkey : r55D ℓ (4 / 3 * y) * A * log 4 ≤ (r55a ℓ - 1 / A) * y ^ ((1 : ℝ) / 3) := by
      have h1 : r55D ℓ (4 / 3 * y) * A * log 4 ≤ 31 / 5 * (7 / 5) :=
        mul_le_mul hDs hL4.le hL40.le (by norm_num)
      have h2 : 3 / 5 * 28 ≤ (r55a ℓ - 1 / A) * y ^ ((1 : ℝ) / 3) :=
        mul_le_mul has hs (by norm_num) (by linarith)
      linarith only [h1, h2]
    have hDpos := r55D_pos hℓ0 ht0
    rw [rangeIIIBound_eq_r55, hus, hgdef, le_div_iff₀ (div_pos (pow_pos hA0 4) hs0), one_mul,
      le_div_iff₀ (mul_pos hDpos hL40)]
    calc A ^ 4 / y ^ ((1 : ℝ) / 3) * (r55D ℓ (4 / 3 * y) * log 4)
        = r55D ℓ (4 / 3 * y) * A * log 4 * A ^ 3 / y ^ ((1 : ℝ) / 3) := by ring
      _ ≤ (r55a ℓ - 1 / A) * y ^ ((1 : ℝ) / 3) * A ^ 3 / y ^ ((1 : ℝ) / 3) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hkey (pow_pos hA0 3).le) hs0.le
      _ = (r55a ℓ - 1 / A) * ℓ := by
          rw [mul_right_comm (r55a ℓ - 1 / A) (y ^ ((1 : ℝ) / 3)) (A ^ 3), mul_div_assoc,
            div_self hs0.ne', mul_one, hℓA]

/-- The explicit facts hold for all large `ℓ`. -/
theorem r55_eventually_facts : ∀ᶠ ℓ in atTop,
    20 ≤ ℓ ∧ 0 < r55G ℓ (4 / 3 * log ℓ + 1) ∧ r55G ℓ (2 * log ℓ) < 0 ∧
      4 / 3 * log ℓ + 1 ≤ 2 * log ℓ ∧ exp 1 ≤ 4 / 3 * log ℓ ∧
      2 * log ℓ < logLogSwitch ℓ ∧ 1 ≤ rangeIIIBound ℓ (4 / 3 * log ℓ) := by
  have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))
  have h2 : ∀ᶠ x : ℝ in atTop,
      6 ≤ x ∧ x / 3 * exp (-(x / 3)) ≤ 1 / 10000 ∧ 28 ≤ x ^ ((1 : ℝ) / 3) := by
    filter_upwards [eventually_ge_atTop 6,
      Tendsto.eventually_lt h1 tendsto_const_nhds (by norm_num : (0 : ℝ) < 1 / 10000),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop 28]
      with x hx1 hx2 hx3
    refine ⟨hx1, ?_, hx3⟩
    have hx2' : x / 3 * exp (-(x / 3)) < 1 / 10000 := by
      simpa only [Function.comp_apply, id, pow_one] using hx2
    exact hx2'.le
  filter_upwards [tendsto_log_atTop.eventually h2, eventually_gt_atTop 0] with ℓ hℓ hℓ0
  exact r55_facts_of hℓ0 hℓ.1 hℓ.2.1 hℓ.2.2

/-! ### The answer to Remark 5.5 -/

/-- **Remark 5.5, answered for all large `ℓ`.** With `L₂* = logLogSwitch ℓ`:
1. the range-III bound strictly increases on `[4/3 log ℓ, t*]` and strictly decreases on
   `[t*, ∞)`, where `4/3 log ℓ < t* ≤ 2 log ℓ < L₂*` (so it does not decrease on range III);
2. the two bounds cross exactly once on `[4/3 log ℓ, ∞)`, at `s_c > L₂*`: range IV is below on
   `[4/3 log ℓ, s_c)` and above on `(s_c, ∞)`;
3. switching at `s_c` (range III on `[4/3 log ℓ, s_c]`, range IV from `s_c` on) guarantees
   `rangeIIIBound ℓ s_c` everywhere on `[4/3 log ℓ, ∞)`, and every other switching point
   `s ≥ 4/3 log ℓ` gives strictly less at some `t ≥ 4/3 log ℓ`: `s_c` is the unique best
   switching point. -/
theorem remark55_best_switch : ∀ᶠ ℓ in atTop, ∃ tstar sc : ℝ,
    4 / 3 * log ℓ < tstar ∧ tstar ≤ 2 * log ℓ ∧ 2 * log ℓ < logLogSwitch ℓ ∧
    StrictMonoOn (rangeIIIBound ℓ) (Icc (4 / 3 * log ℓ) tstar) ∧
    StrictAntiOn (rangeIIIBound ℓ) (Ici tstar) ∧
    logLogSwitch ℓ < sc ∧ rangeIIIBound ℓ sc = rangeIVBound ℓ sc ∧
    (∀ t ∈ Ico (4 / 3 * log ℓ) sc, rangeIVBound ℓ t < rangeIIIBound ℓ t) ∧
    (∀ t ∈ Ioi sc, rangeIIIBound ℓ t < rangeIVBound ℓ t) ∧
    (∀ t ∈ Icc (4 / 3 * log ℓ) sc, rangeIIIBound ℓ sc ≤ rangeIIIBound ℓ t) ∧
    (∀ t ∈ Ici sc, rangeIIIBound ℓ sc ≤ rangeIVBound ℓ t) ∧
    (∀ s ∈ Ici (4 / 3 * log ℓ), s ≠ sc → ∃ t, 4 / 3 * log ℓ ≤ t ∧
      ((t ≤ s ∧ rangeIIIBound ℓ t < rangeIIIBound ℓ sc) ∨
        (s ≤ t ∧ rangeIVBound ℓ t < rangeIIIBound ℓ sc))) := by
  have hAopt := optimalSwitchRatio_bounds
  have hlim := rangeIIILimit_bounds
  have hIII := rangeIIIBound_tendsto (α := 1) one_pos
  have hIV := rangeIVBound_tendsto (α := 1) one_pos
  rw [sqrt_one, div_one] at hIII
  have hcross := crossing_near_optimalSwitchRatio (η := 1) one_pos (by linarith [hAopt.1])
  filter_upwards [r55_eventually_facts,
    Tendsto.eventually_lt hIII tendsto_const_nhds
      (show 7 / 10 / (√2 * log 4) < 1 by linarith [hlim.2]),
    Tendsto.eventually_lt hIV hIII (show 3 * 1 / 18.01 < 7 / 10 / (√2 * log 4) by
      linarith [hlim.1]),
    hcross] with ℓ hF hL1 hLc hT
  obtain ⟨h20, hG1, hG2, h43, he, h2L, hts1⟩ := hF
  simp only [one_mul] at hL1 hLc
  have hℓ1 : (1 : ℝ) < ℓ := by linarith
  have he1 : (1 : ℝ) < exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hts0 : (0 : ℝ) ≤ 4 / 3 * log ℓ := (exp_pos 1).le.trans he
  obtain ⟨tstar, htsa, htsb, hmono, hanti⟩ := r55_unimodal h20 hts0 h43 hG1 hG2
  have hEmono := rangeIVBound_strictMonoOn hℓ1
  set ts := 4 / 3 * log ℓ with hts_def
  set L := logLogSwitch ℓ with hL_def
  have htstar_L : tstar < L := lt_of_le_of_lt htsb h2L
  have hIIIts_L : rangeIIIBound ℓ L < rangeIIIBound ℓ ts := by linarith
  have hL0 : 0 < L := by linarith
  have hT2 := hT.2
  set T := (optimalSwitchRatio + 1) * L with hT_def
  have hLT : L < T := by
    rw [hT_def]; nlinarith [mul_le_mul_of_nonneg_right hAopt.1 hL0.le]
  have hcont : ContinuousOn (fun t => rangeIIIBound ℓ t - rangeIVBound ℓ t) (Icc L T) := by
    intro x hx
    have hx1 : L ≤ x := hx.1
    exact ((hasDerivAt_rangeIIIBound hℓ1 (by linarith)).continuousAt.sub
      (rangeIVBound_continuousAt (ℓ := ℓ) (by linarith))).continuousWithinAt
  obtain ⟨sc, hscI, hsc0⟩ := intermediate_value_Icc' hLT.le hcont
    ⟨show rangeIIIBound ℓ T - rangeIVBound ℓ T ≤ 0 by linarith,
      show 0 ≤ rangeIIIBound ℓ L - rangeIVBound ℓ L by linarith⟩
  have hsc0' : rangeIIIBound ℓ sc - rangeIVBound ℓ sc = 0 := hsc0
  have hsc : rangeIIIBound ℓ sc = rangeIVBound ℓ sc := by linarith
  have hLsc : L < sc := by
    rcases eq_or_lt_of_le hscI.1 with h | h
    · rw [← h] at hsc; linarith
    · exact h
  refine ⟨tstar, sc, htsa, htsb, h2L, hmono, hanti, hLsc, hsc, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    rcases le_or_gt t tstar with h | h
    · have hE : rangeIVBound ℓ t < rangeIVBound ℓ L :=
        hEmono (show exp 1 ≤ t by linarith) (show exp 1 ≤ L by linarith) (by linarith)
      have hI : rangeIIIBound ℓ ts ≤ rangeIIIBound ℓ t :=
        hmono.monotoneOn ⟨le_rfl, htsa.le⟩ ⟨ht1, h⟩ ht1
      linarith
    · have hI : rangeIIIBound ℓ sc < rangeIIIBound ℓ t :=
        hanti (show tstar ≤ t by linarith) (show tstar ≤ sc by linarith) ht2
      have hE : rangeIVBound ℓ t < rangeIVBound ℓ sc :=
        hEmono (show exp 1 ≤ t by linarith) (show exp 1 ≤ sc by linarith) ht2
      linarith
  · intro t ht
    have ht' : sc < t := ht
    have hI : rangeIIIBound ℓ t < rangeIIIBound ℓ sc :=
      hanti (show tstar ≤ sc by linarith) (show tstar ≤ t by linarith) ht'
    have hE : rangeIVBound ℓ sc < rangeIVBound ℓ t :=
      hEmono (show exp 1 ≤ sc by linarith) (show exp 1 ≤ t by linarith) ht'
    linarith
  · intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    rcases le_or_gt t tstar with h | h
    · have h1 : rangeIIIBound ℓ ts ≤ rangeIIIBound ℓ t :=
        hmono.monotoneOn ⟨le_rfl, htsa.le⟩ ⟨ht1, h⟩ ht1
      have h2 : rangeIIIBound ℓ sc < rangeIIIBound ℓ L :=
        hanti (show tstar ≤ L by linarith) (show tstar ≤ sc by linarith) hLsc
      linarith
    · exact hanti.antitoneOn (show tstar ≤ t by linarith) (show tstar ≤ sc by linarith) ht2
  · intro t ht
    have ht' : sc ≤ t := ht
    rw [hsc]
    exact hEmono.monotoneOn (show exp 1 ≤ sc by linarith) (show exp 1 ≤ t by linarith) ht'
  · intro s hs hne
    have hs' : ts ≤ s := hs
    refine ⟨s, hs', ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · right
      refine ⟨le_rfl, ?_⟩
      rw [hsc]
      exact hEmono (show exp 1 ≤ s by linarith) (show exp 1 ≤ sc by linarith) h
    · left
      exact ⟨le_rfl, hanti (show tstar ≤ sc by linarith) (show tstar ≤ s by linarith) h⟩

end LargePrimeGaps
