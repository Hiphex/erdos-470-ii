module

public import Weird470.HDeriv

/-!
# Monotone second derivative estimates

Group the phase increments according to their nearest integer and cut the cell
into a short central interval and two arcs. The result includes both an estimate
for general Lipschitz amplitudes and a simpler small-variation estimate.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {a b : ℕ} {A L D d R M : ℝ} {w : ℕ → ℂ} {φ : ℕ → ℝ} {m : ℤ}
variable {s : Finset ℕ}

private theorem round_mono_real (x y : ℝ) (h : x ≤ y) : round x ≤ round y := by
  rw [round_eq, round_eq]
  exact Int.floor_mono (by linarith)

theorem round_cells {f : ℕ → ℝ} (hd : 0 < d) (hR : 0 ≤ R)
    (hr : Rise (Ico a b) f d R) :
    (((Ico a b).image (fun i => round (f i))).card : ℝ) ≤ 2 + R := by
  by_cases hab : a < b
  · have ha : a ∈ Ico a b := mem_Ico.mpr ⟨le_rfl,hab⟩
    have hm : ∀ m ∈ (Ico a b).image (fun i => round (f i)),
        f a - 1/2 ≤ (m:ℝ) ∧ (m:ℝ) ≤ f a + R + 1/2 := by
      intro m hm
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      have hh := abs_le.mp (abs_sub_round (f i))
      constructor
      · linarith [hr.mono hd _ ha _ hi (mem_Ico.mp hi).1]
      · linarith [hr.upper _ ha _ hi (mem_Ico.mp hi).1]
    refine (separated_count (f := fun z : ℤ => (z:ℝ)) (d := 1) zero_lt_one
      (by linarith : f a - 1/2 ≤ f a + R + 1/2) hm ?_).trans_eq (by ring)
    intro i _ j _ hij
    exact_mod_cast Int.add_one_le_of_lt hij
  · rw [Ico_eq_empty_of_le (le_of_not_gt hab), image_empty, card_empty, Nat.cast_zero]
    positivity

private theorem cell_interval (hd : 0 < d) (hr : Rise (Ico a b) (inc φ) d R) :
    NInterval ((Ico a b).filter (fun i => round (inc φ i) = m)) := by
  intro i hi j hj k hik hkj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have hk := NInterval.ico a b _ hi _ hj k hik hkj
  have h₁ := round_mono_real _ _ (hr.mono hd _ hi _ hk hik)
  have h₂ := round_mono_real _ _ (hr.mono hd _ hk _ hj hkj)
  exact mem_filter.mpr ⟨hk, by omega⟩

private theorem residue_le_half (h : round (inc φ a) = m) :
    |residue φ m a| ≤ 1/2 := by
  rw [residue, ← h]
  exact abs_sub_round _

private theorem cell_arcs (hD : 0 < D) (hd : 0 < d)
    (hr : Rise (Ico a b) (inc φ) d R)
    (hs : s = (Ico a b).filter (fun i => round (inc φ i) = m)) :
    let f := residue φ m
    let lo := s.filter (fun i => f i ≤ -D)
    let hi := (s.filter (fun i => ¬ f i ≤ -D)).filter (fun i => D ≤ f i)
    NInterval lo ∧ Arc lo f D ∧ NInterval hi ∧ Arc hi f D := by
  dsimp only
  subst s
  have hc := cell_interval (m := m) hd hr
  have incM (i : ℕ) (hi : i ∈ (Ico a b).filter (fun i => round (inc φ i) = m))
      (j : ℕ) (hj : j ∈ (Ico a b).filter (fun i => round (inc φ i) = m)) (ij : i ≤ j) :
      residue φ m i ≤ residue φ m j :=
    sub_le_sub (hr.mono hd _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 ij) le_rfl
  refine ⟨?_,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
  · intro i hi j hj k ik kj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hk := hc _ (mem_filter.mp hi).1 _ hj k ik kj
    exact mem_filter.mpr ⟨hk, (incM _ hk _ hj kj).trans hj'⟩
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact ⟨(by linarith [neg_le_abs (residue φ m i)]),residue_le_half (mem_filter.mp hi).2⟩
  · intro i hi j hj
    exact mul_pos_of_neg_of_neg
      ((mem_filter.mp hi).2.trans_lt (neg_neg_of_pos hD))
      ((mem_filter.mp hj).2.trans_lt (neg_neg_of_pos hD))
  · exact fun _ hi _ hj => incM _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
  · intro i hi j hj k ik kj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    have hi₀ := (mem_filter.mp hi).1
    have hk := hc _ hi₀ _ (mem_filter.mp (mem_filter.mp hj).1).1 k ik kj
    have hk' := hi'.trans (incM _ hi₀ _ hk ik)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk,by linarith⟩,hk'⟩
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact ⟨hi'.trans (le_abs_self _),residue_le_half (mem_filter.mp (mem_filter.mp hi).1).2⟩
  · exact fun _ hi _ hj =>
      mul_pos (hD.trans_le (mem_filter.mp hi).2) (hD.trans_le (mem_filter.mp hj).2)
  · exact fun _ hi _ hj => incM _ (mem_filter.mp (mem_filter.mp hi).1).1
      _ (mem_filter.mp (mem_filter.mp hj).1).1


theorem amp_trivial (hw : Amp s w A L) (φ : ℕ → ℝ) :
    ‖∑ i ∈ s, w i * phase (φ i)‖ ≤ s.card * A := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s
    (fun i => ‖w i * phase (φ i)‖) A (fun i hi => by
      rw [norm_mul, norm_phase, mul_one]; exact hw.norm_le i hi)

private theorem cell_bound (hD : 0 < D) (hd : 0 < d) (hA : 0 ≤ A)
    (hw : Amp (Ico a b) w A L) (hr : Rise (Ico a b) (inc φ) d R)
    (harc : ∀ t ⊆ Ico a b, NInterval t → Arc t (residue φ m) D →
      ‖∑ i ∈ t, w i * phase (φ i)‖ ≤ M) :
    ‖∑ i ∈ Ico a b with round (inc φ i) = m, w i * phase (φ i)‖ ≤
      2 * M + (1 + 2 * D / d) * A := by
  let f := residue φ m
  let t := (Ico a b).filter (fun i => round (inc φ i) = m)
  let lo := t.filter (fun i => f i ≤ -D)
  let u := t.filter (fun i => ¬ f i ≤ -D)
  let hi := u.filter (fun i => D ≤ f i)
  let mid := u.filter (fun i => ¬ D ≤ f i)
  have st : t ⊆ Ico a b := filter_subset _ _
  have su : u ⊆ Ico a b := (filter_subset _ _).trans st
  have sm : mid ⊆ Ico a b := (filter_subset _ _).trans su
  have hl : ∀ i ∈ mid, -D ≤ f i ∧ f i ≤ D := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact ⟨(lt_of_not_ge (mem_filter.mp hi).2).le,(lt_of_not_ge hi').le⟩
  have hn : (mid.card:ℝ) ≤ 1 + 2 * D / d := by
    rw [show 2 * D = D - -D by ring]
    refine separated_count hd (by linarith) hl (fun i hi j hj ij => ?_)
    dsimp only [f, residue]
    linarith [hr.lower i (sm hi) j (sm hj) ij]
  have hmid := (amp_trivial (hw.restrict sm) φ).trans (mul_le_mul_of_nonneg_right hn hA)
  obtain ⟨hlo,alo,hhi,ahi⟩ := cell_arcs (m := m) (s := t) hD hd hr rfl
  have hlo' := harc lo ((filter_subset _ _).trans st) hlo alo
  have hhi' := harc hi ((filter_subset _ _).trans su) hhi ahi
  rw [← sum_filter_add_sum_filter_not t (fun i => f i ≤ -D),
    ← sum_filter_add_sum_filter_not u (fun i => D ≤ f i)]
  exact (norm_add_le _ _).trans
    ((add_le_add hlo' ((norm_add_le _ _).trans (add_le_add hhi' hmid))).trans_eq (by ring))

theorem second_raw (hD : 0 < D) (hd : 0 < d) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hw : Amp (Ico a b) w A L) (hr : Rise (Ico a b) (inc φ) d R)
    (harc : ∀ m : ℤ, ∀ t ⊆ Ico a b, NInterval t → Arc t (residue φ m) D →
      ‖∑ i ∈ t, w i * phase (φ i)‖ ≤ M) :
    ‖∑ i ∈ Ico a b, w i * phase (φ i)‖ ≤
      (2 + R) * (2 * M + (1 + 2 * D / d) * A) := by
  let g := fun i => round (inc φ i)
  let t := (Ico a b).image g
  have hm : ∀ i ∈ Ico a b, g i ∈ t := fun i hi => mem_image_of_mem g hi
  rw [← sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le _ _).trans ?_
  have hb := sum_le_card_nsmul t
    (fun m => ‖∑ i ∈ Ico a b with g i = m, w i * phase (φ i)‖)
    (2 * M + (1 + 2 * D / d) * A)
    (fun m _ => cell_bound hD hd hA hw hr (harc m))
  rw [nsmul_eq_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (round_cells hd hR hr) (by positivity))

theorem second_coarse {P : ℝ} (hd : 0 < d) (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : Amp (Ico a b) w A L) (hr : Rise (Ico a b) (inc φ) d R)
    (hP : ((Ico a b).card:ℝ) ≤ P) :
    ‖∑ i ∈ Ico a b, w i * phase (φ i)‖ ≤
      (2+R) * (2 * ((4*A + L*P) / √d) + (1 + 2 * √d / d) * A) := by
  have hP₀ := (Nat.cast_nonneg _).trans hP
  refine second_raw (sqrt_pos.mpr hd) hd hR hA (by positivity) hw hr ?_
  intro m t ht hc H
  obtain ⟨i,j,rfl⟩ := hc.exists_ico
  refine (arc_coarse (sqrt_pos.mpr hd) hA hL (hw.restrict ht) H).trans ?_
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr (card_le_card ht)).trans hP) hL)) (sqrt_nonneg d)


theorem second_simple {P : ℝ} (hD : 0 < D) (hD₁ : D ≤ 1)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : Amp (Ico a b) w A L) (hr : Rise (Ico a b) (inc φ) (D^2) R)
    (hP : ((Ico a b).card:ℝ) ≤ P) :
    ‖∑ i ∈ Ico a b, w i * phase (φ i)‖ ≤
      (2+R) * ((11*A + 2*L*P) / D) := by
  have h := second_coarse (sq_pos_of_pos hD) hR hA hL hw hr hP
  rw [sqrt_sq hD.le] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  field_simp
  nlinarith

theorem arc_reciprocals {f : ℕ → ℝ} (hD : 0 < D) (hD₁ : D ≤ 1) (hd : 0 < d)
    (H : Arc s f D)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + d ≤ f j) :
    (∑ i ∈ s, |f i|⁻¹) ≤ D⁻¹ + (-log D) / d := by
  have hb (i : ℕ) (hi : i ∈ s) : D ≤ |f i| ∧ |f i| ≤ 1 :=
    ⟨(H.bounds _ hi).1,(H.bounds _ hi).2.trans (by norm_num)⟩
  rw [show -log D = log 1 - log D by rw [log_one, zero_sub]]
  by_cases h : ∃ i ∈ s, f i < 0
  · obtain ⟨i,hi,hi'⟩ := h
    have hneg (j : ℕ) (hj : j ∈ s) : f j < 0 := by
      by_contra! hj'
      exact (H.same _ hi _ hj).not_ge (mul_nonpos_of_nonpos_of_nonneg hi'.le hj')
    refine separated_reciprocals (ι := ℕᵒᵈ) (f := fun i => |f i|) s hd hD hD₁ hb ?_
    intro j hj k hk hjk
    rw [abs_of_neg (hneg _ hj), abs_of_neg (hneg _ hk)]
    linarith [hs _ hk _ hj hjk]
  · push Not at h
    refine separated_reciprocals s hd hD hD₁ hb ?_
    intro i hi j hj hij
    rw [abs_of_nonneg (h _ hi), abs_of_nonneg (h _ hj)]
    exact hs _ hi _ hj hij

/-- The weighted bound (6) in terms of the square root D of the step separation. -/
theorem second_weighted (hD : 0 < D) (hD₁ : D ≤ 1)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : Amp (Ico a b) w A L) (hr : Rise (Ico a b) (inc φ) (D^2) R) :
    ‖∑ i ∈ Ico a b, w i * phase (φ i)‖ ≤
      (2+R) * (11*A / D + 2*L*(1-log D) / D^2) := by
  have hd := sq_pos_of_pos hD
  have hlog := neg_nonneg.mpr (log_nonpos hD.le hD₁)
  let M := 4 * A / D + L * (D⁻¹ + (-log D) / D^2)
  have ha (m : ℤ) (t : Finset ℕ) (ht : t ⊆ Ico a b)
      (hc : NInterval t) (h : Arc t (residue φ m) D) :
      ‖∑ i ∈ t, w i * phase (φ i)‖ ≤ M := by
    obtain ⟨i,j,rfl⟩ := hc.exists_ico
    refine (arc_bound hD hA hL (hw.restrict ht) h).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (arc_reciprocals hD hD₁ hd h ?_) hL))
    intro i hi j hj hij
    dsimp only [residue]
    linarith [hr.lower i (ht hi) j (ht hj) hij]
  refine (second_raw hD hd hR hA (by unfold M; positivity) hw hr ha).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold M
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hD₁ hL, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD₁ hA) hD.le]

end Erdos470.Elementary
end
