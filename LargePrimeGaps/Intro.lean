/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import LargePrimeGaps.Defs

/-!
# §1.1: the two gap functions and the example `k = 113`

* `fE_eq_max`: `f_E(k) = max (f_Sh(k), p - k)`, `p = n₁` the least prime `> k`.
* `fE_113_ge`: `f_E(113) ≥ 14` (none of `114, …, 126` has a prime factor `> 113`).
* `fSh_113_ge`: `f_Sh(113) ≥ 12` (`199` and `211` are prime and `200, …, 210` are `113`-smooth).
* `fSh_113_eq_126`: `f_Sh(113) = f_Sh(126)`; `fE_126_eq_fSh`: `f_E(126) = f_Sh(126)`.
* `fSh_113_of_table`, `fE_113_of_table`: the published table value `f_E(126) = 12`
  (Bauer–Bennett, Najman, OEIS A213253), taken as the hypothesis `fE 126 = 12`, gives
  `f_Sh(113) = 12` and `f_E(113) = 14`. The table value itself is not checked here.
-/

namespace LargePrimeGaps

/-- A prime `p > k` has a prime factor `> k`. -/
theorem hasBigPF_of_prime {k p : ℕ} (hp : p.Prime) (hk : k < p) : HasBigPF k p :=
  ⟨hp.pos, p, hp, hk, dvd_rfl⟩

/-- `n < 2(k+1)` has a prime factor `> k` only if `n` itself is a prime `> k`. -/
theorem not_hasBigPF {k n : ℕ} (h : n < 2 * (k + 1)) (hn : n ≤ k ∨ ¬ n.Prime) :
    ¬ HasBigPF k n := by
  rintro ⟨hn0, p, hp, hkp, m, rfl⟩
  rcases hn with h1 | h1
  · have := Nat.le_of_dvd hn0 (dvd_mul_right p m)
    omega
  · rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp at hn0
      · rw [mul_one] at h1; exact h1 hp
    · nlinarith

/-- `n₁` is the least positive integer with a prime factor `> k`. -/
theorem nSeq_zero_le {k n : ℕ} (hn : HasBigPF k n) : nSeq k 0 ≤ n := by
  unfold nSeq; rw [Nat.nth_zero]; exact Nat.sInf_le hn

/-- If `p` is the least prime `> k` and `p < 2(k + 1)`, then `n₁ = p`. -/
theorem nSeq_zero_eq {k p : ℕ} (hp : p.Prime) (hkp : k < p) (hp2 : p < 2 * (k + 1))
    (hmin : ∀ n, k < n → n < p → ¬ n.Prime) : nSeq k 0 = p := by
  refine le_antisymm (nSeq_zero_le (hasBigPF_of_prime hp hkp)) ?_
  unfold nSeq; rw [Nat.nth_zero]
  refine le_csInf ⟨p, hasBigPF_of_prime hp hkp⟩ fun n hn => ?_
  by_contra hlt
  rw [not_le] at hlt
  rcases le_or_gt n k with h | h
  · exact not_hasBigPF (by omega) (Or.inl h) hn
  · exact not_hasBigPF (by omega) (Or.inr (hmin n h hlt)) hn

/-- **Erdős's and Shorey's functions**: `f_E(k) = max(f_Sh(k), p − k)`. -/
theorem fE_eq_max (k : ℕ) : fE k = max (fSh k) ((nSeq k 0 - k : ℕ) : ℕ∞) := by
  classical
  have hinf := hasBigPF_infinite k
  have h0 : HasBigPF k (nSeq k 0) := Nat.nth_mem_of_infinite hinf 0
  have hk0 : k < nSeq k 0 := by
    obtain ⟨hpos, q, -, hkq, hqd⟩ := h0
    exact lt_of_lt_of_le hkq (Nat.le_of_dvd hpos hqd)
  apply le_antisymm
  · by_cases hT : fSh k = ⊤
    · rw [hT]; simp
    obtain ⟨F, hF⟩ := ENat.ne_top_iff_exists.1 hT
    have hgap : ∀ i, nSeq k (i + 1) - nSeq k i ≤ F := fun i => by
      have : ((nSeq k (i + 1) - nSeq k i : ℕ) : ℕ∞) ≤ fSh k :=
        le_iSup (fun i => ((nSeq k (i + 1) - nSeq k i : ℕ) : ℕ∞)) i
      rw [← hF] at this
      exact_mod_cast this
    have hmax : ((max F (nSeq k 0 - k) : ℕ) : ℕ∞) = max (F : ℕ∞) ((nSeq k 0 - k : ℕ) : ℕ∞) :=
      Monotone.map_max (fun a b h => by exact_mod_cast h)
    rw [← hF, ← hmax]
    apply fE_le
    intro x hx
    set c := Nat.count (HasBigPF k) x
    have hyS : HasBigPF k (Nat.nth (HasBigPF k) c) := Nat.nth_mem_of_infinite hinf c
    have hyx : x ≤ Nat.nth (HasBigPF k) c := by
      rw [Nat.nth_count_eq_sInf]
      obtain ⟨n, hn, hxn⟩ := hinf.exists_gt x
      exact (Nat.sInf_mem (s := {i | HasBigPF k i ∧ x ≤ i}) ⟨n, hn, hxn.le⟩).2
    obtain ⟨-, q, hq, hkq, hqd⟩ := hyS
    refine ⟨Nat.nth (HasBigPF k) c - x, ?_, q, hq, hkq, by rwa [Nat.add_sub_cancel' hyx]⟩
    rcases Nat.eq_zero_or_pos c with hc | hc
    · have : Nat.nth (HasBigPF k) c = nSeq k 0 := by rw [hc]; rfl
      rw [this] at hyx ⊢
      have := le_max_right F (nSeq k 0 - k)
      omega
    · obtain ⟨j, hj⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
      have hlt : Nat.nth (HasBigPF k) j < x := Nat.nth_lt_of_lt_count (by omega)
      have := hgap j
      have := le_max_left F (nSeq k 0 - k)
      unfold nSeq at *
      rw [hj] at hyx ⊢
      omega
  · unfold fE
    refine le_iInf₂ fun f hf => max_le (fSh_le hf) ?_
    obtain ⟨i, hi, q, hq, hkq, hqd⟩ := hf (k + 1) (by omega)
    have := nSeq_zero_le (k := k) ⟨by omega, q, hq, hkq, hqd⟩
    exact_mod_cast (by omega : nSeq k 0 - k ≤ f)

/-- `f_E(113) ≥ 14`: no prime `> 113` divides any of `114, …, 126`. -/
theorem fE_113_ge : 14 ≤ fE 113 := by
  unfold fE
  refine le_iInf₂ fun f hf => ?_
  by_contra hlt
  rw [not_le] at hlt
  have hf14 : f < 14 := by exact_mod_cast hlt
  obtain ⟨i, hi, q, hq, hkq, hqd⟩ := hf 114 (by norm_num)
  have hi13 : i < 13 := by omega
  have hn : ¬ HasBigPF 113 (114 + i) :=
    not_hasBigPF (by omega) (Or.inr (by interval_cases i <;> norm_num))
  exact hn ⟨by omega, q, hq, hkq, hqd⟩

/-- `Nat.count` does not change across an interval without elements of `p`. -/
theorem count_eq_of_none {p : ℕ → Prop} [DecidablePred p] {a : ℕ} :
    ∀ b : ℕ, (∀ n, a ≤ n → n < a + b → ¬ p n) → Nat.count p (a + b) = Nat.count p a
  | 0, _ => rfl
  | b + 1, h => by
    have hn : ¬ p (a + b) := h _ (by omega) (by omega)
    rw [← add_assoc, Nat.count_succ]
    simp only [hn, ↓reduceIte, add_zero]
    exact count_eq_of_none b fun n h1 h2 => h n h1 (by omega)

/-- `f_Sh(113) ≥ 12`: `199` and `211` are consecutive integers with a prime factor `> 113`. -/
theorem fSh_113_ge : 12 ≤ fSh 113 := by
  classical
  have h199 : HasBigPF 113 199 := hasBigPF_of_prime (by norm_num) (by norm_num)
  have h211 : HasBigPF 113 211 := hasBigPF_of_prime (by norm_num) (by norm_num)
  have hc : Nat.count (HasBigPF 113) 211 = Nat.count (HasBigPF 113) 199 + 1 := by
    rw [show 211 = 200 + 11 from rfl, count_eq_of_none 11 fun n h1 h2 =>
      not_hasBigPF (by omega) (Or.inr (by interval_cases n <;> norm_num)),
      show 200 = 199 + 1 from rfl, Nat.count_succ]
    simp only [h199, ↓reduceIte]
  have e1 : nSeq 113 (Nat.count (HasBigPF 113) 199) = 199 := Nat.nth_count h199
  have e2 : nSeq 113 (Nat.count (HasBigPF 113) 199 + 1) = 211 := by
    rw [← hc]; exact Nat.nth_count h211
  have := le_iSup (fun i => ((nSeq 113 (i + 1) - nSeq 113 i : ℕ) : ℕ∞))
    (Nat.count (HasBigPF 113) 199)
  simp only [e1, e2] at this
  exact this

/-- `f_Sh(113) = f_Sh(126)`: there is no prime in `(113, 126]`. -/
theorem fSh_113_eq_126 : fSh 113 = fSh 126 := by
  have : HasBigPF 113 = HasBigPF 126 := by
    funext n
    refine propext ⟨fun ⟨h0, p, hp, hkp, hpn⟩ => ⟨h0, p, hp, ?_, hpn⟩,
      fun ⟨h0, p, hp, hkp, hpn⟩ => ⟨h0, p, hp, by omega, hpn⟩⟩
    by_contra hle
    rw [not_lt] at hle
    interval_cases p <;> norm_num at hp
  unfold fSh nSeq
  rw [this]

/-- `n₁ = 127` for `k = 113`. -/
theorem nSeq_113_zero : nSeq 113 0 = 127 :=
  nSeq_zero_eq (by norm_num) (by norm_num) (by norm_num)
    fun n h1 h2 => by interval_cases n <;> norm_num

/-- `n₁ = 127` for `k = 126`. -/
theorem nSeq_126_zero : nSeq 126 0 = 127 :=
  nSeq_zero_eq (by norm_num) (by norm_num) (by norm_num) fun n h1 h2 => by omega

/-- `f_E(126) = f_Sh(126)`, since `127` is prime. -/
theorem fE_126_eq_fSh : fE 126 = fSh 126 := by
  rw [fE_eq_max, nSeq_126_zero]
  refine max_eq_left (le_trans ?_ (fSh_113_eq_126 ▸ fSh_113_ge))
  norm_num

/-- With the published table value `f_E(126) = 12` (Bauer–Bennett, Math. Comp. 77 (2008);
Najman, Arch. Math. 97 (2011); OEIS A213253): `f_Sh(113) = 12`. -/
theorem fSh_113_of_table (h : fE 126 = 12) : fSh 113 = 12 := by
  rw [fSh_113_eq_126, ← fE_126_eq_fSh, h]

/-- With the published table value `f_E(126) = 12`: `f_E(113) = 14`. -/
theorem fE_113_of_table (h : fE 126 = 12) : fE 113 = 14 := by
  rw [fE_eq_max, nSeq_113_zero, fSh_113_of_table h]
  norm_num

end LargePrimeGaps
