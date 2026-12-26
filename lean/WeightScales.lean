import WeightedBlock

/-!
# Choosing one system of cutoffs for all weighted dyadic blocks

W is a fixed accuracy parameter. The divisor level R can grow without
bound. We use a second, auxiliary set of scales at level R solely to
reuse the deterministic lattice error estimates for an enlarged cell.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

structure WeightScale (X H M A B R ℓ T : ℕ) (q J a b d W C L : ℝ) : Prop where
  cut : CutScale X H M A B (R^2*ℓ) (R^2*ℓ) q J a b
    ((R:ℝ)^25) ((R:ℝ)^105) q (Real.sqrt (Real.sqrt R))
  large : 10^60 ≤ W
  tests : W^2000 ≤ T
  level : T ≤ R
  de : d = W^25
  square : M^2 ≤ 2*X
  length : 1 ≤ ℓ
  Cpos : 1 ≤ C
  Cup : C+1 ≤ W
  Lpos : 0 ≤ L
  Lup : L ≤ C*q

variable {X H M A B U R ℓ T : ℕ} {q J a b d W C L : ℝ}

namespace WeightScale
variable (h : WeightScale X H M A B R ℓ T q J a b d W C L)
include h

theorem W1 : 1 ≤ W := by linarith only [h.large]
theorem Wp : 0 < W := zero_lt_one.trans_le h.W1
theorem d1 : 1 ≤ d := h.de ▸ one_le_pow₀ h.W1
theorem dp : 0 < d := zero_lt_one.trans_le h.d1
theorem Cp : 0 < C := zero_lt_one.trans_le h.Cpos
theorem CW : C ≤ W := by linarith only [h.Cup]
theorem DW : d^4 = W^100 := by rw [h.de,← pow_mul]
theorem WR : W^2000 ≤ (R:ℝ) := h.tests.trans (Nat.cast_le.mpr h.level)
theorem WR' : W ≤ (R:ℝ) := (le_self_pow₀ h.W1 (by norm_num : 2000 ≠ 0)).trans h.WR
theorem R1 : 1 ≤ (R:ℝ) := h.W1.trans h.WR'
theorem Rp : 0 < (R:ℝ) := zero_lt_one.trans_le h.R1
theorem Rnat : 1 ≤ R := by exact_mod_cast h.R1
theorem Rlow : (R:ℝ)^4 ≤ ((R:ℝ)^25)^2 := by
  rw [← pow_mul]
  exact pow_le_pow_right₀ h.R1 (by norm_num)
theorem AR : R^4 ≤ A := by exact_mod_cast ((h.Rlow.trans h.cut.alarge).trans h.cut.Aside)
theorem BR : R^4 ≤ B := by exact_mod_cast ((h.Rlow.trans h.cut.blarge).trans h.cut.Bside)
theorem aW : W^1000 ≤ a :=
  (pow_le_pow_right₀ h.W1 (by norm_num : 1000 ≤ 2000)).trans
    (h.WR.trans ((le_self_pow₀ h.R1 (by norm_num : 4 ≠ 0)).trans (h.Rlow.trans h.cut.alarge)))
theorem bW : W^1000 ≤ b :=
  (pow_le_pow_right₀ h.W1 (by norm_num : 1000 ≤ 2000)).trans
    (h.WR.trans ((le_self_pow₀ h.R1 (by norm_num : 4 ≠ 0)).trans (h.Rlow.trans h.cut.blarge)))
theorem largeM : R ≤ M := by
  exact_mod_cast (le_self_pow₀ h.R1 (by norm_num : 4 ≠ 0)).trans (h.Rlow.trans h.cut.dm)
theorem highM : M*R^2 ≤ H := by
  have he : (R:ℝ)^2 ≤ b := (pow_le_pow_right₀ h.R1 (by norm_num : 2 ≤ 4)).trans
    (h.Rlow.trans h.cut.blarge)
  suffices (M:ℝ)*(R:ℝ)^2 ≤ H by exact_mod_cast this
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (M:ℝ))).trans_eq h.cut.bm
theorem shortM : R*M ≤ H := by
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) R)).trans h.highM

theorem cells : ResReady X H M B R ℓ ℓ := by
  have hh := h.cut.sep
  have hm := h.cut.short
  have hR := h.Rnat
  have hu : ℓ ≤ R^2*ℓ := Nat.le_mul_of_pos_left _ (by positivity)
  let N := 64*H+1
  have : NeZero N := ⟨by unfold N; omega⟩
  have hb := h.cut.ready (N := N) rfl
  refine ⟨by exact_mod_cast h.cut.m,by omega,h.square,h.highM.trans (by omega),hb.shiftB,
    h.length,hb.cellWidth,h.length,(Nat.mul_le_mul_left 2 hu).trans hb.bandWidth,?_,?_⟩
  · rw [Nat.mul_comm ℓ (R^2)]
    exact (Nat.mul_le_mul_left _ hu).trans hb.slopeRound
  · rw [Nat.mul_comm ℓ (R^2)]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)).trans hb.slopeStep

end WeightScale


private lemma fourth_root (R : ℕ) : Real.sqrt (Real.sqrt R)^4 = R := by
  rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

private lemma scale_floor {r a : ℝ} (hr : 2 ≤ r) (ha : 1 ≤ a) :
    a*r^100 ≤ (⌊a*r^102⌋₊:ℝ) := by
  have hr1 : 1 ≤ r := by linarith
  have he : 2 ≤ r^2 := hr.trans (le_self_pow₀ hr1 (by norm_num))
  have ht : 1 ≤ a*r^100 := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hr1)
  have he' := mul_le_mul_of_nonneg_left he (le_trans zero_le_one ht)
  rw [mul_assoc _ _ (r^2),← pow_add,show 100+2=102 by decide] at he'
  linarith only [Nat.lt_floor_add_one (a*r^102),ht,he']

theorem make_weight_scale (h : BilinearRange X H U R T) (hW : (10:ℝ)^60 ≤ W)
    (ht : W^2000 ≤ T) (hC : 1 ≤ C) (hc : C+1 ≤ W) (hl : 0 ≤ L) (hL : L ≤ C*H/X)
    (hM : U < M) (hs : M ≤ (X+H).sqrt) :
    ∃ A B ℓ : ℕ, WeightScale X H M A B R ℓ T
      (H/(X:ℝ)) ((H:ℝ)^2/X) (M*(H/(X:ℝ))) (H/(M:ℝ)) (W^25) W C L := by
  let q := H/(X:ℝ)
  let a := M*q
  let b := H/(M:ℝ)
  let y := Real.sqrt (Real.sqrt R)
  have hW1 : 1 ≤ W := by linarith only [hW]
  have hR : (10:ℝ)^60 ≤ R := hW.trans ((le_self_pow₀ hW1 (by norm_num : 2000 ≠ 0)).trans
    (ht.trans (Nat.cast_le.mpr h.level)))
  have hR2 : 2 ≤ (R:ℝ) := by linarith only [hR]
  have hr : 1 ≤ (R:ℝ) := by linarith only [hR]
  have hrp := zero_lt_one.trans_le hr
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (by have := h.x; omega : 1 ≤ X)
  have hx := zero_lt_one.trans_le hx1
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hm := zero_lt_one.trans_le hm1
  have hx' : 0 < X := by have := h.x; omega
  have hr' : 0 < R := by exact_mod_cast hrp
  have hy' := Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (show 0 < R^500 * X by positivity) h.lower)
  have hy1 : 1 ≤ (H:ℝ) := by exact_mod_cast hy'
  have hy := zero_lt_one.trans_le hy1
  have hq : 0 < q := by unfold q; positivity
  have hs' : M^2 ≤ 2*X := by
    rw [sq]
    exact (Nat.le_sqrt.mp hs).trans (by have := h.sep; omega)
  have ha : (R:ℝ)^500 ≤ a := by
    unfold a q
    rw [← mul_div_assoc,le_div_iff₀ hx]
    exact_mod_cast h.lower.trans (Nat.mul_le_mul_right _ hM.le)
  have hb : (R:ℝ)^250 ≤ b := by
    have hab : a ≤ 2*b := by
      unfold a q b
      have he : (M:ℝ)^2 ≤ 2*X := by exact_mod_cast hs'
      rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hx hm]
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right he hy.le).trans_eq (by ring))
    have he : 2*(R:ℝ)^250 ≤ (R:ℝ)^500 := by
      apply le_trans _ (pow_le_pow_right₀ hr (by decide : 251 ≤ 500))
      rw [show 251 = 250 + 1 by decide,pow_succ' _ 250]
      exact mul_le_mul_of_nonneg_right hR2 (by positivity)
    linarith only [he,ha,hab]
  have ha' := (pow_le_pow_right₀ hr (by norm_num : 250 ≤ 500)).trans ha
  have ha1 := (one_le_pow₀ hr).trans ha'
  have hap := zero_lt_one.trans_le ha1
  have hb1 := (one_le_pow₀ hr).trans hb
  have hbp := zero_lt_one.trans_le hb1
  have hbm : b*M = H := by unfold b; field_simp
  have hmH : M ≤ H := by
    exact_mod_cast (le_mul_of_one_le_left hm.le hb1).trans_eq hbm
  have hys : y^4 = R := fourth_root R
  have hylarge : 10^6 ≤ y := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by unfold y; positivity) (by decide : 4 ≠ 0)).mp
    rw [hys]
    exact le_trans (by norm_num) hR
  have hyd : (R:ℝ)^25 = y^100 := by rw [← hys,← pow_mul]
  have hyw : y^1000 = (R:ℝ)^250 := by rw [← hys,← pow_mul]
  have hA : ((R:ℝ)^25)^2 ≤ a := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hr (by norm_num)).trans ha'
  have hB : ((R:ℝ)^25)^2 ≤ b := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hr (by norm_num)).trans hb
  have hdm : ((R:ℝ)^25)^2 ≤ M := by
    apply hA.trans
    exact mul_le_of_le_one_right hm.le ((div_le_one hx).mpr
      (Nat.cast_le.mpr (by have := h.sep; omega : H ≤ X)))
  have hsmall : q*((H:ℝ)^2/X)*((R:ℝ)^105)^2*((R:ℝ)^25)^6 ≤ 1 := by
    have he : (R:ℝ)^500*H^3 ≤ (X:ℝ)^2 := by exact_mod_cast h.upper
    rw [show q*((H:ℝ)^2/X)*((R:ℝ)^105)^2*((R:ℝ)^25)^6 =
      (R:ℝ)^360*H^3/(X:ℝ)^2 by unfold q; ring,div_le_iff₀ (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by norm_num)) (by positivity)).trans he
  let ℓ := ⌊a*(R:ℝ)^102⌋₊
  have hlower : a*(R:ℝ)^100 ≤ ℓ := scale_floor hR2 ha1
  have hℓ : 1 ≤ ℓ := by
    exact_mod_cast (one_le_mul_of_one_le_of_one_le ha1 (one_le_pow₀ hr)).trans hlower
  have hY : (↑(R^2*ℓ):ℝ) ≤ a*(R:ℝ)^104 := by
    rw [Nat.cast_mul,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ a*(R:ℝ)^102))
      (sq_nonneg (R:ℝ))).trans_eq (by ring)
  have hYlow : a*((R:ℝ)^25)^4 ≤ (↑(R^2*ℓ):ℝ) := by
    rw [← pow_mul, Nat.cast_mul,Nat.cast_pow]
    exact hlower.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr))
  refine ⟨⌊8*a⌋₊,⌊8*b⌋₊,ℓ,?_,hW,ht,h.level,rfl,hs',hℓ,hC,hc,hl,by rwa [← mul_div_assoc]⟩
  refine ⟨?_,hylarge,hyd,(le_of_eq hyw).trans ha',(le_of_eq hyw).trans hb,rfl,rfl,?_,h.sep,hmH⟩
  · refine ⟨hx1,hy1,hm1,hdm,hq,by field_simp,by ring,rfl,hbm,by field_simp,
      one_le_pow₀ hr,one_le_pow₀ hr,hA,hB,hsmall,h.log.trans (le_self_pow₀ hr (by norm_num)),
      Nat.floor_le (by positivity),Nat.floor_le (by positivity),?_,hYlow,hYlow,hq.le,?_⟩
    · exact hY.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) hap.le)
    · exact le_mul_of_one_le_left hq.le (by norm_num)
  · rw [← pow_mul]
    exact hY.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by norm_num)) hap.le)

#print axioms make_weight_scale

#print axioms WeightScale.cells

end Erdos470.Elementary
end
