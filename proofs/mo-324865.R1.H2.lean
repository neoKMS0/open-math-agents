import OMAReductions.R_mo_324865_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith

-- Credit: @neoKMS0
-- The primitive-root comparison is outlined in the merged reduction by @AndrewG179.

open Finset Polynomial

namespace QFactorialRoot

private theorem sine_le_on_window (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hba : b ≤ Real.pi - a) : Real.sin a ≤ Real.sin b := by
  by_cases hb : b ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hab
  · rw [← Real.sin_pi_sub b]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

private theorem sine_lt_on_window (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hba : b < Real.pi - a) : Real.sin a < Real.sin b := by
  by_cases hb : b ≤ Real.pi / 2
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hab
  · rw [← Real.sin_pi_sub b]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

private noncomputable def canonicalRoot (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / d)

private theorem norm_canonical_sub_one (d m : ℕ) :
    ‖canonicalRoot d ^ m - 1‖ = 2 * |Real.sin ((m : ℝ) * (Real.pi / d))| := by
  unfold canonicalRoot
  rw [← Complex.exp_nat_mul]
  have h : (m : ℂ) * (2 * Real.pi * Complex.I / d) =
      Complex.I * ((2 * (m : ℝ) * (Real.pi / d) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * (m : ℝ) * (Real.pi / d)) / 2 = (m : ℝ) * (Real.pi / d) by ring]
  simp [Real.norm_eq_abs]

private theorem norm_geom_canonical (d m : ℕ) (hd : 1 < d) (hm : 0 < m) (hmd : m < d) :
    ‖∑ j ∈ range m, canonicalRoot d ^ j‖ =
      Real.sin ((m : ℝ) * (Real.pi / d)) / Real.sin (Real.pi / d) := by
  have hz := (Complex.isPrimitiveRoot_exp d (by omega : d ≠ 0)).pow_ne_one_of_pos_of_lt
    (show (1 : ℕ) ≠ 0 by decide) hd
  have hz' : canonicalRoot d ≠ 1 := by simpa [canonicalRoot] using hz
  have hd' : 0 < (d : ℝ) := by positivity
  let t := Real.pi / (d : ℝ)
  have ht : 0 < t := div_pos Real.pi_pos hd'
  have hdt : (d : ℝ) * t = Real.pi := by
    dsimp [t]
    field_simp
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmd' : (m : ℝ) < (d : ℝ) := by exact_mod_cast hmd
  have hmt : (m : ℝ) * t < Real.pi :=
    hdt ▸ mul_lt_mul_of_pos_right hmd' ht
  have hts : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_right this ht.le
    linarith)
  have hmts : 0 < Real.sin ((m : ℝ) * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hm' ht) hmt
  rw [geom_sum_eq hz', norm_div, norm_canonical_sub_one]
  have hone := norm_canonical_sub_one d 1
  simp only [pow_one, Nat.cast_one, one_mul] at hone
  rw [hone]
  change (2 * |Real.sin ((m : ℝ) * t)|) / (2 * |Real.sin t|) = _
  rw [abs_of_pos hmts, abs_of_pos hts, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem transfer_geom_product {n d : ℕ} {z w : ℂ}
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w d)
    (h : (∏ i ∈ range n, ∑ j ∈ range (i + 1), z ^ j) = -1) :
    (∏ i ∈ range n, ∑ j ∈ range (i + 1), w ^ j) = -1 := by
  let F : ℚ[X] := (∏ i ∈ range n, ∑ j ∈ range (i + 1), X ^ j) + 1
  have hF : aeval z F = 0 := by simp [F, h]
  have hdvd : minpoly ℚ z ∣ F := minpoly.dvd ℚ z hF
  rw [← cyclotomic_eq_minpoly_rat hz hd, cyclotomic_eq_minpoly_rat hw hd] at hdvd
  obtain ⟨g, hg⟩ := hdvd
  have hwF : aeval w F = 0 := by rw [hg, map_mul, minpoly.aeval, zero_mul]
  have hwF' : (∏ i ∈ range n, ∑ j ∈ range (i + 1), w ^ j) + 1 = 0 := by
    simpa [F] using hwF
  exact eq_neg_of_add_eq_zero_left hwF'

private theorem product_at_one_ne (n : ℕ) :
    (∏ i ∈ range n, ∑ j ∈ range (i + 1), (1 : ℂ) ^ j) ≠ -1 := by
  intro h
  let v : ℕ := ∏ i ∈ range n, (i + 1)
  have hcast : (∏ i ∈ range n, ∑ j ∈ range (i + 1), (1 : ℂ) ^ j) = (v : ℂ) := by
    unfold v
    push_cast
    simp
  have hreal : (v : ℝ) = -1 := by
    simpa only [Complex.natCast_re, Complex.neg_re, Complex.one_re]
      using congrArg Complex.re (hcast.symm.trans h)
  have hnonneg : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg _
  linarith

theorem geom_product_at_root_ne (n : ℕ) (hn : 0 < n) (z : ℂ)
    (hroot : z ^ (∑ i ∈ range n, i) = 1) :
    (∏ i ∈ range n, ∑ j ∈ range (i + 1), z ^ j) ≠ -1 := by
  by_cases hn3 : n < 3
  · have hsmall : n = 1 ∨ n = 2 := by omega
    rcases hsmall with rfl | rfl
    · norm_num [Finset.prod_range_succ, Finset.sum_range_succ]
    · have hz1 : z = 1 := by simpa [Finset.sum_range_succ] using hroot
      exact hz1 ▸ product_at_one_ne 2
  by_cases hz1 : z = 1
  · exact hz1 ▸ product_at_one_ne n
  let d := orderOf z
  have hN : 0 < ∑ i ∈ range n, i := by
    have hmem : 1 ∈ range n := mem_range.mpr (by omega)
    exact lt_of_lt_of_le Nat.zero_lt_one (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hroot) hN
  have hz : IsPrimitiveRoot z d := IsPrimitiveRoot.orderOf z
  intro heq
  by_cases hdn : d ≤ n
  · have hzsum : (∑ j ∈ range d, z ^ j) = 0 := by
      rw [geom_sum_eq hz1, hz.pow_eq_one, sub_self, zero_div]
    have hzero : (∏ i ∈ range n, ∑ j ∈ range (i + 1), z ^ j) = 0 := by
      apply prod_eq_zero (i := d - 1) (mem_range.mpr (by omega))
      rwa [show d - 1 + 1 = d by omega]
    rw [hzero] at heq
    norm_num at heq
  have hdn' : n < d := by omega
  have hd' : 1 < d := by omega
  let w := canonicalRoot d
  have hw : IsPrimitiveRoot w d := Complex.isPrimitiveRoot_exp d (by omega)
  have heqw := transfer_geom_product hd hz hw heq
  let t := Real.pi / (d : ℝ)
  have ht : 0 < t := div_pos Real.pi_pos (by positivity)
  have hdt : (d : ℝ) * t = Real.pi := by
    dsimp [t]
    field_simp
  have hts : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi ht
    have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd'
    have := mul_lt_mul_of_pos_right hdR ht
    linarith
  have hw_le (i : ℕ) (hi : i ∈ range n) : 1 ≤ ‖∑ j ∈ range (i + 1), w ^ j‖ := by
    have him : i + 1 < d := by
      have := mem_range.mp hi
      omega
    rw [norm_geom_canonical d (i + 1) hd' (by omega) him, le_div_iff₀ hts, one_mul]
    apply sine_le_on_window t _ ht.le
    · have hm : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 1)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm ht.le
    · have hm : ((i + 1 : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : i + 1 + 1 ≤ d)
      have hm' := mul_le_mul_of_nonneg_right hm ht.le
      linarith
  have hw2 : 1 < ‖∑ j ∈ range 2, w ^ j‖ := by
    rw [norm_geom_canonical d 2 hd' (by decide) (by omega), lt_div_iff₀ hts, one_mul]
    norm_num only [Nat.cast_ofNat]
    apply sine_lt_on_window t _ ht.le (by linarith)
    have hdR : (3 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 3 < d)
    have := mul_lt_mul_of_pos_right hdR ht
    linarith
  have hprod : 1 < ‖∏ i ∈ range n, ∑ j ∈ range (i + 1), w ^ j‖ := by
    rw [norm_prod]
    have hi : 1 ∈ range n := mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase _ _ hi]
    have hrest : 1 ≤ ∏ i ∈ (range n).erase 1, ‖∑ j ∈ range (i + 1), w ^ j‖ :=
      Finset.one_le_prod fun i h => hw_le i (Finset.mem_of_mem_erase h)
    exact hw2.trans_le (le_mul_of_one_le_right (norm_nonneg _) hrest)
  simp [heqw] at hprod

end QFactorialRoot

theorem OMA.solution : OMA.R_mo_324865_R1.H2 := by
  intro n hn z _ hroot
  exact QFactorialRoot.geom_product_at_root_ne n hn z hroot
