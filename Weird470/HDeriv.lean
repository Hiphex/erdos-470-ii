module

public import Weird470.ProdDefs
public import Weird470.Resonance

/-!
# Discrete derivative bounds for sums in turns

On a monotone arc, division by the chord makes an exponential sum telescope.
The increment is signed. Its reciprocal decreases on either side of zero.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def inc (φ : ℕ → ℝ) (i : ℕ) : ℝ := φ (i + 1) - φ i
def residue (φ : ℕ → ℝ) (m : ℤ) (i : ℕ) : ℝ := inc φ i - (m : ℝ)

private def chordInv (x : ℝ) : ℂ := (phase x - 1)⁻¹

private theorem chord_pos {x : ℝ} (hx : 0 < |x|) (hx' : |x| ≤ 1/2) :
    0 < ‖phase x - 1‖ := (by linarith : 0 < 4*|x|).trans_le (le_norm_phase_sub_one hx')

private theorem chord_norm {x : ℝ} (hx : 0 < |x|) (hx' : |x| ≤ 1/2) :
    ‖chordInv x‖ ≤ |x|⁻¹ := by
  rw [chordInv, norm_inv]
  exact (inv_le_inv₀ (chord_pos hx hx') hx).mpr (by linarith [le_norm_phase_sub_one hx'])

private theorem chord_motion {x y : ℝ} (hx : 0 < |x|) (hy : 0 < |y|)
    (hx' : |x| ≤ 1/2) (hy' : |y| ≤ 1/2) (hs : 0 < x * y) (hxy : x ≤ y) :
    ‖chordInv x - chordInv y‖ ≤ x⁻¹ - y⁻¹ := by
  have hx0 := chord_pos hx hx'
  have hy0 := chord_pos hy hy'
  rw [chordInv, chordInv, inv_sub_inv (norm_pos_iff.mp hx0) (norm_pos_iff.mp hy0),
    sub_sub_sub_cancel_right, norm_div, norm_mul, inv_sub_inv (abs_pos.mp hx) (abs_pos.mp hy)]
  have hnum : ‖phase y - phase x‖ ≤ 16 * (y-x) := by
    have h := norm_phase_sub_one_le (y-x)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    rw [show phase y - phase x = (phase (y-x) - 1) * phase x by
      rw [sub_mul, one_mul, ← phase_add, sub_add_cancel], norm_mul, norm_phase, mul_one]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (sub_nonneg.mpr hxy))
  have hden : 16 * (x * y) ≤ ‖phase x - 1‖ * ‖phase y - 1‖ := by
    rw [← abs_of_pos hs, abs_mul, show 16 * (|x| * |y|) = 4 * |x| * (4 * |y|) by ring]
    exact mul_le_mul (le_norm_phase_sub_one hx') (le_norm_phase_sub_one hy')
      (by positivity) hx0.le
  rw [div_le_div_iff₀ (by positivity) hs]
  calc
    _ ≤ (16 * (y-x)) * (x*y) := mul_le_mul_of_nonneg_right hnum hs.le
    _ = (y-x) * (16 * (x*y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hxy)

private theorem phase_telescope (φ : ℕ → ℝ) (m : ℤ) (i : ℕ)
    (h : 0 < |residue φ m i|) (h' : |residue φ m i| ≤ 1/2) :
    phase (φ i) = (phase (φ (i+1)) - phase (φ i)) * chordInv (residue φ m i) := by
  have he : phase (φ (i+1)) = phase (φ i) * phase (residue φ m i) := by
    rw [residue, phase_sub, phase_int, map_one, mul_one, ← phase_add, inc, add_sub_cancel]
  rw [he, show phase (φ i) * phase (residue φ m i) - phase (φ i) =
      phase (φ i) * (phase (residue φ m i) - 1) by ring, chordInv, mul_assoc,
    mul_inv_cancel₀ (norm_pos_iff.mp (chord_pos h h')), mul_one]

/-- A bounded amplitude with successive differences controlled by L. -/
structure Amp (s : Finset ℕ) (w : ℕ → ℂ) (A L : ℝ) : Prop where
  norm_le : ∀ i ∈ s, ‖w i‖ ≤ A
  step : ∀ i ∈ s, i+1 ∈ s → ‖w (i+1) - w i‖ ≤ L

theorem Amp.restrict {s t : Finset ℕ} {w : ℕ → ℂ} {A L : ℝ}
    (hw : Amp s w A L) (h : t ⊆ s) : Amp t w A L :=
  ⟨fun i hi => hw.norm_le i (h hi), fun i hi hi' => hw.step i (h hi) (h hi')⟩

structure Arc (s : Finset ℕ) (d : ℕ → ℝ) (D : ℝ) : Prop where
  bounds : ∀ i ∈ s, D ≤ |d i| ∧ |d i| ≤ 1/2
  same : ∀ i ∈ s, ∀ j ∈ s, 0 < d i * d j
  mono : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → d i ≤ d j

theorem Arc.restrict {s t : Finset ℕ} {d : ℕ → ℝ} {D : ℝ}
    (hd : Arc s d D) (h : t ⊆ s) : Arc t d D :=
  ⟨fun i hi => hd.bounds i (h hi), fun i hi j hj => hd.same i (h hi) j (h hj),
    fun i hi j hj => hd.mono i (h hi) j (h hj)⟩

variable {a b : ℕ} {A L D : ℝ} {w : ℕ → ℂ} {φ : ℕ → ℝ} {m : ℤ}

private theorem arc_aux (hab : a ≤ b) (hD : 0 < D) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : Amp (Ico a (b+1)) w A L) (hd : Arc (Ico a (b+1)) (residue φ m) D) :
    ‖(∑ i ∈ Ico a (b+1), w i * phase (φ i)) -
      w b * phase (φ (b+1)) * chordInv (residue φ m b)‖ ≤
      A * (2 * D⁻¹ - (residue φ m b)⁻¹) +
      L * ∑ i ∈ Ico a (b+1), |residue φ m i|⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha : a ∈ Ico a (a+1) := mem_Ico.mpr ⟨le_rfl, by omega⟩
    obtain ⟨hl, hu⟩ := hd.bounds _ ha
    have h := hD.trans_le hl
    have hi := (inv_le_inv₀ h hD).mpr hl
    have hii : (residue φ m a)⁻¹ ≤ D⁻¹ := (le_abs_self _).trans (by rwa [abs_inv])
    rw [Nat.Ico_succ_singleton, sum_singleton, sum_singleton]
    rw [show w a * phase (φ a) - w a * phase (φ (a+1)) * chordInv (residue φ m a) =
        -(w a * phase (φ a) * chordInv (residue φ m a)) by
      have ht := congrArg (w a * ·) (phase_telescope φ m a h hu)
      linear_combination ht,
      norm_neg, norm_mul, norm_mul, norm_phase, mul_one]
    exact (mul_le_mul (hw.norm_le _ ha) ((chord_norm h hu).trans hi)
      (norm_nonneg _) hA).trans (by nlinarith [show 0 ≤ L * |residue φ m a|⁻¹ by positivity])
  | succ b hab ih =>
    have hsub : Ico a (b+1) ⊆ Ico a (b+1+1) :=
      fun i hi => mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
    specialize ih (hw.restrict hsub) (hd.restrict hsub)
    have hb : b ∈ Ico a (b+1+1) := mem_Ico.mpr ⟨hab, by omega⟩
    have hc : b+1 ∈ Ico a (b+1+1) := mem_Ico.mpr ⟨by omega, by omega⟩
    obtain ⟨hb₁, hb₂⟩ := hd.bounds _ hb
    obtain ⟨hc₁, hc₂⟩ := hd.bounds _ hc
    have hv := chord_motion (hD.trans_le hb₁) (hD.trans_le hc₁) hb₂ hc₂
      (hd.same _ hb _ hc) (hd.mono _ hb _ hc (by omega))
    have ht : w (b+1) * phase (φ (b+1)) =
        w (b+1) * ((phase (φ (b+1+1)) - phase (φ (b+1))) * chordInv (residue φ m (b+1))) :=
      congrArg (w (b+1) * ·) (phase_telescope φ m (b+1) (hD.trans_le hc₁) hc₂)
    rw [sum_Ico_succ_top (show a ≤ b+1 by omega), sum_Ico_succ_top (show a ≤ b+1 by omega)]
    set S := ∑ i ∈ Ico a (b+1), w i * phase (φ i)
    rw [show S + w (b+1) * phase (φ (b+1)) -
          w (b+1) * phase (φ (b+1+1)) * chordInv (residue φ m (b+1)) =
        (S - w b * phase (φ (b+1)) * chordInv (residue φ m b)) +
        (w b * phase (φ (b+1)) * (chordInv (residue φ m b) - chordInv (residue φ m (b+1))) +
        (w b - w (b+1)) * phase (φ (b+1)) * chordInv (residue φ m (b+1))) by
      linear_combination ht]
    refine (norm_add_le _ _).trans ((add_le_add ih (norm_add_le _ _)).trans ?_)
    rw [norm_mul, norm_mul, norm_phase, mul_one, norm_mul (a := (w b - w (b+1)) * _),
      norm_mul (w b - w (b+1)), norm_phase, mul_one, norm_sub_rev (w b)]
    have h₁ := mul_le_mul (hw.norm_le _ hb) hv (norm_nonneg _) hA
    have h₂ := mul_le_mul (hw.step _ hb hc) (chord_norm (hD.trans_le hc₁) hc₂)
      (norm_nonneg _) hL
    linarith

theorem arc_bound (hD : 0 < D) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : Amp (Ico a b) w A L) (hd : Arc (Ico a b) (residue φ m) D) :
    ‖∑ i ∈ Ico a b, w i * phase (φ i)‖ ≤
      4 * A / D + L * ∑ i ∈ Ico a b, |residue φ m i|⁻¹ := by
  by_cases hab : a < b
  · cases b with
    | zero => omega
    | succ b =>
      have hb : b ∈ Ico a (b+1) := mem_Ico.mpr ⟨by omega, by omega⟩
      have h := arc_aux (Nat.le_of_lt_succ hab) hD hA hL hw hd
      obtain ⟨hl, hu⟩ := hd.bounds _ hb
      have hx := hD.trans_le hl
      have hi := (inv_le_inv₀ hx hD).mpr hl
      have hii : -(residue φ m b)⁻¹ ≤ D⁻¹ := (neg_le_abs _).trans (by rwa [abs_inv])
      have ht : ‖w b * phase (φ (b+1)) * chordInv (residue φ m b)‖ ≤ A * D⁻¹ := by
        rw [norm_mul, norm_mul, norm_phase, mul_one]
        exact mul_le_mul (hw.norm_le _ hb) ((chord_norm hx hu).trans hi) (norm_nonneg _) hA
      refine (norm_le_norm_sub_add _ _).trans ((add_le_add h ht).trans ?_)
      rw [div_eq_mul_inv]
      nlinarith
  · rw [Ico_eq_empty_of_le (le_of_not_gt hab), sum_empty, sum_empty, norm_zero]
    positivity

/-- A simpler first derivative estimate when the amplitude has small total variation. -/
theorem arc_coarse (hD : 0 < D) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : Amp (Ico a b) w A L) (hd : Arc (Ico a b) (residue φ m) D) :
    ‖∑ i ∈ Ico a b, w i * phase (φ i)‖ ≤
      (4 * A + L * ((Ico a b).card : ℝ)) / D := by
  have h : (∑ i ∈ Ico a b, |residue φ m i|⁻¹) ≤ (Ico a b).card * D⁻¹ := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (Ico a b)
      (fun i => |residue φ m i|⁻¹) D⁻¹ (fun i hi =>
        (inv_le_inv₀ (hD.trans_le (hd.bounds _ hi).1) hD).mpr (hd.bounds _ hi).1)
  exact (arc_bound hD hA hL hw hd).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h hL)).trans_eq (by ring))


/-- Harmonic sum on a separated set, in any order of increasing values. -/
theorem separated_reciprocals {ι : Type} [LinearOrder ι] (s : Finset ι)
    {f : ι → ℝ} {d D R : ℝ} (hd : 0 < d) (hD : 0 < D) (hR : D ≤ R)
    (hb : ∀ i ∈ s, D ≤ f i ∧ f i ≤ R)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + d ≤ f j) :
    (∑ i ∈ s, (f i)⁻¹) ≤ D⁻¹ + (log R - log D) / d := by
  classical
  induction s using Finset.induction_on_max generalizing R with
  | empty =>
    rw [sum_empty]
    exact add_nonneg (by positivity) (div_nonneg
      (sub_nonneg.mpr (log_le_log hD hR)) hd.le)
  | insert a s ha ih =>
    have hna : a ∉ s := fun h => (ha a h).false
    rw [sum_insert hna]
    obtain ⟨hl,hu⟩ := hb a (mem_insert_self _ _)
    have hpos := hD.trans_le hl
    have hsub (i : ι) (hi : i ∈ s) : D ≤ f i ∧ f i ≤ f a - d :=
      ⟨(hb i (mem_insert_of_mem hi)).1, le_sub_iff_add_le.mpr
        (hs i (mem_insert_of_mem hi) a (mem_insert_self _ _) (ha i hi))⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · rw [sum_empty, add_zero]
      exact ((inv_le_inv₀ hpos hD).mpr hl).trans
        (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (log_le_log hD hR)) hd.le))
    have hR' := (hsub i hi).1.trans (hsub i hi).2
    specialize ih hR' hsub (fun j hj k hk => hs j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have hpos' := hD.trans_le hR'
    have hlog := log_le_sub_one_of_pos (div_pos hpos' hpos)
    rw [log_div hpos'.ne' hpos.ne', sub_div, div_self hpos.ne'] at hlog
    have hinv : (f a)⁻¹ ≤ (log R - log (f a - d)) / d := by
      rw [le_div_iff₀ hd, mul_comm, ← div_eq_mul_inv]
      linarith [log_le_log hpos hu]
    exact (add_le_add hinv ih).trans_eq (by ring)

def NInterval (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k : ℕ, i ≤ k → k ≤ j → k ∈ s

theorem NInterval.ico (a b : ℕ) : NInterval (Ico a b) := by
  exact fun i hi j hj _ hik hkj => mem_Ico.mpr
    ⟨(mem_Ico.mp hi).1.trans hik, hkj.trans_lt (mem_Ico.mp hj).2⟩

theorem NInterval.exists_ico {s : Finset ℕ} (hs : NInterval s) :
    ∃ a b, s = Ico a b := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact ⟨0,0,by simp⟩
  refine ⟨s.min' h,s.max' h+1,?_⟩
  ext k
  rw [mem_Ico, Nat.lt_succ_iff]
  exact ⟨fun hk => ⟨s.min'_le _ hk, s.le_max' _ hk⟩, fun ⟨h₁,h₂⟩ =>
    hs _ (s.min'_mem h) _ (s.max'_mem h) k h₁ h₂⟩

/-- Separated rising phase increments. Only the lower bound is required on individual
steps. The upper bound controls the total range of all increments. -/
structure Rise (s : Finset ℕ) (f : ℕ → ℝ) (d R : ℝ) : Prop where
  lower : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + d ≤ f j
  upper : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → f j ≤ f i + R

theorem Rise.mono {s : Finset ℕ} {f : ℕ → ℝ} {d R : ℝ}
    (hr : Rise s f d R) (hd : 0 < d) (i : ℕ) (hi : i ∈ s)
    (j : ℕ) (hj : j ∈ s) (h : i ≤ j) : f i ≤ f j := by
  rcases h.eq_or_lt with rfl | h'
  · exact le_rfl
  · exact (le_add_of_nonneg_right hd.le).trans (hr.lower _ hi _ hj h')
