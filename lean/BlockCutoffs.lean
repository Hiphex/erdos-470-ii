import GridAlgebra

/-!
# Verifying the Fourier cutoffs and the cell widths

With d = W^100, the normalized frequency and phase bounds are J d
and J W^2000. The remaining estimates account for all integer parts.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

structure CutScale (X H M A B ℓ K : ℕ) (q J a b d R L W : ℝ) : Prop
    extends CellScale X H M A B ℓ K q J a b d R L where
  Wlarge : 10^6 ≤ W
  de : d = W^100
  alow : W^1000 ≤ a
  blow : W^1000 ≤ b
  Aeq : A = ⌊8*a⌋₊
  Beq : B = ⌊8*b⌋₊
  Kup : (K:ℝ) ≤ a*d^5
  sep : 2*H ≤ X
  short : M ≤ H

namespace CutScale

variable {N : ℕ} [NeZero N] {X H M A B ℓ K : ℕ} {q J a b d R L W : ℝ}
  (h : CutScale X H M A B ℓ K q J a b d R L W)

include h

theorem W1 : 1 ≤ W := by linarith only [h.Wlarge]
theorem Wp : 0 < W := zero_lt_one.trans_le h.W1
theorem dW : W ≤ d := h.de ▸ le_self_pow₀ h.W1 (by norm_num)
theorem d2 : 2 ≤ d := by linarith only [h.Wlarge,h.dW]

theorem Aside : a ≤ (A:ℝ) := by
  rw [h.Aeq]
  linarith only [Nat.lt_floor_add_one (8*a), h.a1]

theorem Bside : b ≤ (B:ℝ) := by
  rw [h.Beq]
  linarith only [Nat.lt_floor_add_one (8*b), h.b1]

theorem area_low : J ≤ (A:ℝ)*B := by
  rw [h.Jab]
  exact mul_le_mul h.Aside h.Bside h.bp.le (Nat.cast_nonneg _)

theorem rad : Cyclic.radius A B (d^2) ≤ 24*d^6/J := by
  unfold Cyclic.radius
  rw [← pow_mul, show 2*3=6 by norm_num]
  exact div_le_div_of_nonneg_left (by positivity) h.Jp h.area_low

theorem rad_le : Cyclic.radius A B (d^2) ≤ 24 := by
  apply h.rad.trans
  rw [div_le_iff₀ h.Jp, h.de, ← pow_mul]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h.W1 (by norm_num : 100*6 ≤ 1000)).trans
    (h.alow.trans h.aJ)) (by norm_num)

private lemma cutA : 2*d^2 ≤ A := by
  have hw := h.Wp
  apply le_trans _ (h.alow.trans h.Aside)
  rw [h.de, ← pow_mul]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ W by linarith only [h.Wlarge])
    (by positivity : 0 ≤ W^(100*2))).trans (by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h.W1 (by norm_num))

private lemma cutB : 12*(d^2)^3 ≤ B := by
  have hw := h.Wp
  apply le_trans _ (h.blow.trans h.Bside)
  rw [h.de, ← pow_mul, ← pow_mul]
  exact (mul_le_mul_of_nonneg_right (show 12 ≤ W by linarith only [h.Wlarge])
    (by positivity : 0 ≤ W^(100*2*3))).trans (by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h.W1 (by norm_num))

private lemma cutDenom : 2*d^2 ≤ (⌊W^201⌋₊:ℝ) := by
  have he : W^201 = d^2 * W := by rw [h.de, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 2) h.dlarge
  nlinarith only [Nat.lt_floor_add_one (W^201), he, hd,
    mul_le_mul_of_nonneg_left h.Wlarge (sq_nonneg d)]

private lemma cutNum : 2*d^2*d^2 + Cyclic.radius A B (d^2) ≤ (⌊W^401⌋₊:ℝ) := by
  have he : W^401 = d^4 * W := by rw [h.de, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 4) h.dlarge
  linarith only [Nat.lt_floor_add_one (W^401), he, hd, h.rad_le,
    mul_le_mul_of_nonneg_left h.Wlarge (by positivity : 0 ≤ d^4)]

private lemma cutOffset {u : ZMod N} (hhi : (N:ℝ) ≤ 65*H) (hu : u ∈ wideRows N H d) :
    Cyclic.radius A B (d^2) * (N*(u.val:ℝ)/X) + 1/2 ≤ (⌊W^602⌋₊:ℝ) := by
  have hJ := h.Jp
  have hx := h.xp
  have hn : N*(u.val:ℝ)/X ≤ 130*J := by
    have hu' : (u.val:ℝ) ≤ 2*H := by exact_mod_cast (mem_gridRows.mp (wideRows_sub hu)).2
    calc
      _ ≤ 65*H*(2*H)/(X:ℝ) := by gcongr
      _ = _ := by rw [h.Jy, ← h.qx]; field_simp; ring
  apply le_trans (add_le_add (mul_le_mul h.rad hn (by positivity) (by positivity)) (le_refl _))
  rw [show 24*d^6/J*(130*J) = 3120*d^6 by field_simp; ring]
  have he : W^601 = d^6 * W := by rw [h.de, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 6) h.dlarge
  linarith only [Nat.lt_floor_add_one (W^602), he, hd,
    pow_le_pow_right₀ h.W1 (by norm_num : 601 ≤ 602),
    mul_le_mul_of_nonneg_left h.Wlarge (by positivity : 0 ≤ d^6)]

private lemma cutAngle {u : ZMod N} (hlo : (H:ℝ) ≤ N) (hu : u ∈ wideRows N H d) :
    J*d * X ≤ d^2 * (N*(u.val:ℝ)) := by
  have hd := h.dp
  have hu' := (mem_filter.mp hu).2
  calc
    _ = d^2 * (H*(H/d)) := by rw [h.Jy, ← h.qx]; field_simp
    _ ≤ _ := by gcongr



omit [NeZero N] in
private lemma cutVariation (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    L + 192 * (2*Real.pi * (((⌊W^401⌋₊:ℝ)/X)*N)) ≤
      (4*(J*W^2000)/N)*(1/W^1000) := by
  have hw := h.Wp
  have hx := h.xp
  have hy := h.yp
  have hn := hy.trans_le hlo
  have hq := h.qpos
  have hJ := h.Jp
  have hp := Real.pi_pos
  have hu : 65*(10^6 + 192*2*4*65*W^401) ≤ 4*W^1000 := by
    have he : W^403 = W^401 * W^2 := by rw [← pow_add]
    have hm : ((10:ℝ)^6)^2 ≤ W^2 := pow_le_pow_left₀ (by positivity) h.Wlarge _
    linarith only [one_le_pow₀ (n := 401) h.W1, he,
      mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ W^401),
      pow_le_pow_right₀ h.W1 (by norm_num : 403 ≤ 1000)]
  calc
    _ ≤ 10^6*q + 192*(2*4*(W^401/X*(65*H))) := by
      have := Nat.floor_le (by positivity : 0 ≤ W^401)
      have := h.Lupper
      have := Real.pi_lt_four.le
      gcongr
    _ = (65*(10^6 + 192*2*4*65*W^401))*(q/65) := by rw [← h.qx]; field_simp
    _ ≤ 4*W^1000*(q/65) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (4*(J*W^2000)/(65*H))*(1/W^1000) := by rw [h.Jy]; field_simp
    _ ≤ _ := by gcongr

theorem admissible (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    Admissible (bandParams W d J) X A B (wideRows N H d) 192 L (1/W^1000) := by
  have hw := h.Wp
  have hJ := h.Jp
  have hd := h.dp
  exact ⟨one_le_pow₀ h.dlarge,h.cutA,h.cutB,h.cutDenom,h.cutNum,
    mul_pos hJ hd,fun _ hu => h.cutAngle hlo hu,fun _ hu => h.cutOffset hhi hu,
    mul_pos hJ (pow_pos hw _),h.cutVariation hlo hhi⟩

private lemma shiftA : 4*M*H/(X-H) ≤ A := by
  have hx := h.xp
  have hy := h.yp
  have hs : 2*(H:ℝ) ≤ X := by exact_mod_cast h.sep
  have hgap : (0:ℝ) < X-(H:ℝ) := by linarith
  have hX : H ≤ X := by have := h.sep; omega
  rw [h.Aeq]
  apply Nat.le_floor
  apply (Nat.cast_div_le (m := 4*M*H) (n := X-H)).trans
  rw [Nat.cast_sub hX, div_le_iff₀ hgap, h.am]
  push_cast
  have he : (H:ℝ) ≤ 2*q*(X-(H:ℝ)) := by
    linarith only [h.qx, mul_le_mul_of_nonneg_left hs h.qpos.le]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) M)]

private lemma shiftB : 2*H/M ≤ B := by
  have hm := h.mp
  have hb := h.bp
  rw [h.Beq]
  apply Nat.le_floor
  apply (Nat.cast_div_le (m := 2*H) (n := M)).trans
  rw [div_le_iff₀ hm, Nat.cast_mul, Nat.cast_ofNat, ← h.bm]
  nlinarith [mul_pos hm hb]

private lemma shortA : A ≤ X := by
  have hd := h.dp
  have hd' : 8 ≤ d^2 := by
    have ht : 8 ≤ d := by linarith only [h.Wlarge,h.dW]
    exact ht.trans (le_self_pow₀ h.dlarge (by norm_num))
  have hq : 8*q ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left h.relative (by norm_num : (0:ℝ) ≤ 8)).trans
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact hd'
  have hm : M ≤ X := by have := h.short; have := h.sep; omega
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans h.Aup
  rw [h.am, mul_left_comm]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hq).trans (Nat.cast_le.mpr hm)

private lemma pad {N : ℕ} (hN : N = 64*H+1) : 4*H + 2*M*B + 1 < N := by
  have he : (M:ℝ)*B ≤ 8*H := by
    apply (mul_le_mul_of_nonneg_left h.Bup (Nat.cast_nonneg _)).trans_eq
    rw [← h.bm]
    ring
  have he' : M*B ≤ 8*H := by exact_mod_cast he
  have hp : 1 ≤ H := by exact_mod_cast h.y
  rw [Nat.mul_assoc]
  omega



private lemma widths : 2 ≤ ℓ ∧ 2 ≤ K := by
  have he : 2 ≤ a*d^4 := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ d^4) h.a1)
    exact h.d2.trans (le_self_pow₀ h.dlarge (by norm_num))
  exact ⟨by exact_mod_cast he.trans h.ℓlow, by exact_mod_cast he.trans h.Klow⟩

private lemma small_five : q*J*R^2*d^5 ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.dlarge (by norm_num : 5 ≤ 6))
    (mul_nonneg (mul_nonneg h.qpos.le h.Jp.le) (sq_nonneg R))).trans h.small

private lemma slopeRound : K*ℓ ≤ M := by
  have hd := h.dp
  have ha := h.ap
  have hq := h.qpos
  have hJ := h.Jp
  have hr := h.Rp
  have he : q*a*R*d^5 ≤ 1 := by
    apply le_trans _ h.small_five
    have := h.aJ
    have := le_self_pow₀ h.Rlarge (by norm_num : 2 ≠ 0)
    gcongr
  suffices (K:ℝ)*ℓ ≤ M by exact_mod_cast this
  calc
    _ ≤ a*d^5*(a*R) := by
      have := h.Kup
      have := h.ℓup
      gcongr
    _ = M*(q*a*R*d^5) := by rw [h.am]; ring
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) he

private lemma slopeStep : K*X*ℓ^2 ≤ M^3 := by
  have hd := h.dp
  have ha := h.ap
  have hr := h.Rp
  suffices (K:ℝ)*X*(ℓ:ℝ)^2 ≤ (M:ℝ)^3 by exact_mod_cast this
  calc
    _ ≤ a*d^5*X*(a*R)^2 := by
      have := h.Kup
      have := h.ℓup
      gcongr
    _ = (M:ℝ)^3 * (q*J*R^2*d^5) := by rw [h.am, h.Jy, ← h.qx]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h.small_five

omit [NeZero N] in
theorem group_size (hN : N = 64*H+1) : (H:ℝ) ≤ N ∧ (N:ℝ) ≤ 65*H := by
  have hp : 1 ≤ H := by exact_mod_cast h.y
  exact ⟨by exact_mod_cast (by omega : H ≤ N), by exact_mod_cast (by omega : N ≤ 65*H)⟩

theorem ready (hN : N = 64*H+1) :
    BlockReady (bandParams W d J) (wideRows N H d) X H M A B ℓ K 192 L (1/W^1000) := by
  obtain ⟨hlo,hhi⟩ := h.group_size hN
  obtain ⟨hℓ,hK⟩ := h.widths
  refine ⟨h.pad hN,wideRows_sub,h.admissible hlo hhi,h.shiftA,h.shiftB,h.shortA,
    by omega,by omega,?_,?_,h.slopeRound,h.slopeStep⟩
  · exact (Nat.mul_le_mul_right ℓ hK).trans h.slopeRound
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left K hℓ).trans h.slopeRound

theorem cost (hN : N = 64*H+1) :
    blockCost (bandParams W d J) (wideRows N H d) X H M A B ℓ K 192 L (1/W^1000) ≤
      ((H:ℝ)/W^15)^4 := by
  obtain ⟨hlo,hhi⟩ := h.group_size hN
  exact h.total_cost (by have := h.sep; omega) h.Wlarge h.de hlo hhi

#print axioms admissible
#print axioms ready
#print axioms cost

end CutScale
end PrimeReduction.Lattice
end
