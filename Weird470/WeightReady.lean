module

public import Weird470.WeightFourier

/-!
# Verification of the row bounds and wave test ranges
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary.WeightScale
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {N : ℕ} [NeZero N] {X H M A B R ℓ T : ℕ} {q J a b d W C L : ℝ}
  (h : WeightScale X H M A B R ℓ T q J a b d W C L)
include h

theorem wide : ((H:ℝ)/d^2)⁻¹ * (((C+1)*A)*((C+1)*B)) ≤ 64*W^2*q*d^2 := by
  have hy := h.cut.yp
  have hd := h.dp
  have hc := h.Cp
  have hw := h.Wp
  have harea := h.cut.area
  have hJ := h.cut.Jp
  calc
    _ = ((H:ℝ)/d^2)⁻¹ * ((C+1)^2*((A:ℝ)*B)) := by ring
    _ ≤ ((H:ℝ)/d^2)⁻¹ * (W^2*(64*J)) := by
      have := h.Cup
      gcongr
    _ = _ := by rw [h.cut.Jy]; field_simp

theorem small :
    Real.sqrt (2*M/(X:ℝ)*((C+1)*A)) * ((C+1)*B) *
      (2 * Real.sqrt ((H:ℝ)/d^2)) ≤ 64*W^2*J/d := by
  have hx := h.cut.xp
  have hd := h.dp
  have hc := h.Cp
  have hw := h.Wp
  have ha := h.cut.ap
  have hb := h.cut.bp
  have hq := h.cut.qpos
  have he : Real.sqrt (2*M/(X:ℝ)*((C+1)*A)) * Real.sqrt ((H:ℝ)/d^2) ≤
      4*W*a/d := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ 2*M/(X:ℝ)*(W^2*(8*a))*((H:ℝ)/d^2) := by
        have := h.Cup.trans (le_self_pow₀ h.W1 (by norm_num : 2 ≠ 0))
        have := h.cut.Aup
        gcongr
      _ = _ := by rw [h.cut.am,← h.cut.qx]; field_simp; ring
  calc
    _ = 2 * (Real.sqrt (2*M/(X:ℝ)*((C+1)*A)) * Real.sqrt ((H:ℝ)/d^2)) *
        ((C+1)*B) := by ring
    _ ≤ 2 * (4*W*a/d) * (W*(8*b)) := by
      have := h.Cup
      have := h.cut.Bup
      gcongr
    _ = _ := by rw [h.cut.Jab]; ring

omit [NeZero N] in
private lemma test_freq (hlo : (H:ℝ) ≤ N) : J*W^2000/N ≤ T*(H:ℝ)/X := by
  have hx := h.cut.xp
  have hy := h.cut.yp
  have hw := h.Wp
  have hJ := h.cut.Jp
  calc
    _ ≤ J*T/(H:ℝ) := by have := h.tests; gcongr
    _ = _ := by rw [h.cut.Jy,← h.cut.qx]; have := h.cut.qpos; field_simp

omit [NeZero N] in
private lemma test_error (hlo : (H:ℝ) ≤ N) : (H:ℝ)/T ≤ N * (1/W^1000) := by
  have hw := h.Wp
  rw [mul_one_div]
  have := (pow_le_pow_right₀ h.W1 (by norm_num : 1000 ≤ 2000)).trans h.tests
  gcongr

theorem ready (hN : N = 64*H+1) :
    WeightedReady (bandParams W (d^4) J) N X H M A B R ℓ ℓ T C L (d^4) d
      (64*W^2*J/d) (64*W^2*q*d^2) (1/W^1000) := by
  have hw := h.Wp
  have ho := h.cut.ready hN
  obtain ⟨hlo,hhi⟩ := h.cut.group_size hN
  refine ⟨h.cells,h.largeM,h.shortM,h.cut.short,by exact_mod_cast h.cut.y,h.cut.sep,
    ho.shiftA,ho.shortA,h.AR,h.BR,ho.pad,h.dp,one_le_pow₀ h.d1,rfl,h.wide,h.small,
    h.admissible hlo hhi,?_,?_,h.test_freq hlo,h.test_error hlo⟩
  · exact Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (by positivity : 0 ≤ W^201)).trans
      ((pow_le_pow_right₀ h.W1 (by norm_num)).trans h.tests))
  · exact Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (by positivity : 0 ≤ W^401)).trans
      ((pow_le_pow_right₀ h.W1 (by norm_num)).trans h.tests))


end Erdos470.Elementary.WeightScale
end
