import Cyclic
import Mathlib.Algebra.Order.Round

/-!
# A finite alternative for a rectangular exponential sum

If the sum is large, many column phases are near integers. A close pair
gives a small denominator. Counting the same hits a second time improves
the approximation to the scale of the reciprocal area.
-/

open Finset
noncomputable section
namespace PrimeReduction.Cyclic

def gap (x : ℝ) := |x - round x|

theorem gap_nonneg (x : ℝ) : 0 ≤ gap x := abs_nonneg _

theorem gap_le_half (x : ℝ) : gap x ≤ 1/2 := abs_sub_round x

theorem gap_le (x : ℝ) (m : ℤ) : gap x ≤ |x - (m:ℝ)| := round_le x m

theorem phase_int (m : ℤ) : phase m = 1 := by
  rw [phase, Complex.ofReal_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem gap_chord (x : ℝ) : 4 * gap x ≤ ‖phase x - 1‖ := by
  have h := le_norm_phase_sub_one (abs_sub_round x)
  simpa only [gap, phase_sub, phase_int, map_one, mul_one] using h

theorem geom_interval (m n : ℕ) (x : ℝ) :
    ‖∑ i ∈ Ico m n, phase ((i:ℝ)*x)‖ * (2 * gap x) ≤ 1 := by
  by_cases hmn : m ≤ n
  · have he : (∑ i ∈ Ico m n, phase ((i:ℝ)*x)) * (phase x - 1) =
        phase ((n:ℝ)*x) - phase ((m:ℝ)*x) := by
      rw [sum_mul]
      refine Eq.trans ?_ (sum_Ico_sub (fun i : ℕ => phase ((i:ℝ)*x)) hmn)
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, phase_add, mul_sub, mul_one]
    have h := norm_sub_le (phase ((n:ℝ)*x)) (phase ((m:ℝ)*x))
    rw [norm_phase, norm_phase, ← he, norm_mul] at h
    have hc := (mul_le_mul_of_nonneg_left (gap_chord x)
      (norm_nonneg (∑ i ∈ Ico m n, phase ((i:ℝ)*x)))).trans h
    linarith
  · simp [Ico_eq_empty_of_le (le_of_not_ge hmn)]

/-- Count separated points in a closed interval by deleting its rightmost point. -/
theorem separated_count {ι : Type} [LinearOrder ι] {s : Finset ι} {L R d : ℝ}
    {f : ι → ℝ} (hd : 0 < d) (hLR : L ≤ R)
    (hf : ∀ i ∈ s, L ≤ f i ∧ f i ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + d ≤ f j) :
    (s.card:ℝ) ≤ 1 + (R-L)/d := by
  classical
  induction s using Finset.induction_on_max generalizing R with
  | empty => simp; exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hLR) hd.le)
  | insert a s hmax ih =>
    have ha := hf a (mem_insert_self _ _)
    have hne : a ∉ s := fun h => (hmax a h).false
    have hsmall (i : ι) (hi : i ∈ s) : L ≤ f i ∧ f i ≤ f a - d := by
      have hi' : i ∈ insert a s := mem_insert_of_mem hi
      exact ⟨(hf i hi').1,le_sub_iff_add_le.mpr
        (hsep i hi' a (mem_insert_self _ _) (hmax i hi))⟩
    rw [card_insert_of_notMem hne, Nat.cast_add, Nat.cast_one]
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := hs
      have h0 := (hsmall i hi).1.trans (hsmall i hi).2
      have h1 := ih h0 hsmall (fun j hj k hk =>
        hsep j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      apply (add_le_add_left h1 1).trans
      field_simp
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero, zero_add]
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hLR) hd.le)

/-- Count separated points lying near the integer lattice. -/
theorem near_integer_count {ι : Type} [LinearOrder ι] {s : Finset ι} {L R d r : ℝ}
    {f : ι → ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hLR : L ≤ R)
    (hf : ∀ i ∈ s, L ≤ f i ∧ f i ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + d ≤ f j)
    (hgap : ∀ i ∈ s, gap (f i) ≤ r) :
    (s.card:ℝ) ≤ (R-L+2) * (1 + 2*r/d) := by
  classical
  let m (i : ι) := round (f i)
  let t := s.image m
  have hcard : (t.card:ℝ) ≤ R-L+2 := by
    have ht (z : ℤ) (hz : z ∈ t) : L-1/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ R+1/2 := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have h := hf i hi
      have h' := abs_le.mp (abs_sub_round (f i))
      unfold m
      constructor <;> linarith
    have h := separated_count (f := fun z : ℤ => (z:ℝ)) (d := 1)
      (by norm_num) (by linarith : L-1/2 ≤ R+1/2) ht
      (fun i _ j _ hij => by exact_mod_cast (by omega : i+1 ≤ j))
    linarith
  have hfib (z : ℤ) : ((s.filter fun i => m i = z).card:ℝ) ≤ 1 + 2*r/d := by
    let w := s.filter (fun i => m i = z)
    have hw (i : ι) (hi : i ∈ w) : (z:ℝ)-r ≤ f i ∧ f i ≤ (z:ℝ)+r := by
      obtain ⟨hi',rfl⟩ := mem_filter.mp hi
      have h := abs_le.mp (hgap i hi')
      unfold m
      constructor <;> linarith
    have h := separated_count hd (by linarith : (z:ℝ)-r ≤ (z:ℝ)+r) hw
      (fun i hi j hj => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
    rwa [show (z:ℝ)+r-(z-r) = 2*r by ring] at h
  rw [card_eq_sum_card_fiberwise (f := m) (t := t) (fun i hi => mem_image_of_mem m hi),
    Nat.cast_sum]
  apply (sum_le_card_nsmul _ _ _ (fun z _ => hfib z)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)



variable {A B : ℕ} {T θ : ℝ} {s : Finset ℕ}

private lemma close_pair (hT : 1 ≤ T) (hA : 2*T ≤ A)
    (hs : s ⊆ Icc 1 A) (hcard : (A:ℝ)/T < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ (j:ℝ) - i ≤ 2*T := by
  by_contra! h
  have h₀ : 0 < T := by linarith
  have hc := separated_count (s := s) (f := fun i : ℕ => (i:ℝ))
    (by positivity : 0 < 2*T) (Nat.cast_nonneg A)
    (fun i hi => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (mem_Icc.mp (hs hi)).2⟩)
    (fun i hi j hj hij => by linarith [h i hi j hj hij])
  have hle : 1 + ((A:ℝ)-0)/(2*T) ≤ A/T := by
    field_simp
    linarith
  exact hcard.not_ge (hc.trans hle)

private lemma gap_neg_le (x : ℝ) : gap (-x) ≤ gap x := by
  apply (gap_le _ (-round x)).trans_eq
  rw [Int.cast_neg, show -x - -(round x:ℝ) = -(x - round x) by ring, abs_neg]
  rfl

private lemma multiply_hits {q : ℕ} {h : ℤ} {a : ℕ}
    (hq : (q:ℝ) ≤ 2*T) (ha : gap (a*θ) ≤ T/B) :
    gap (a*|(q:ℝ)*θ-h|) ≤ 2*T^2/B := by
  have ht : 0 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have h₀ : gap (a*((q:ℝ)*θ-h)) ≤ 2*T^2/B := by
    apply (gap_le _ ((q:ℤ)*round (a*θ) - a*h)).trans
    push_cast
    rw [show (a:ℝ)*(q*θ-h)-(q*(round (a*θ):ℝ)-a*h) = q*(a*θ-round (a*θ)) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    apply (mul_le_mul hq ha (gap_nonneg _) (by positivity)).trans_eq
    ring
  rcases le_total 0 ((q:ℝ)*θ-h) with hpos | hneg
  · rwa [abs_of_nonneg hpos]
  · rw [abs_of_nonpos hneg, mul_neg]
    exact (gap_neg_le _).trans h₀

private lemma sharpen_count {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : ρ ≤ Δ)
    (ht : 0 < T) (ha : 0 < (A:ℝ)) (hb : 0 < (B:ℝ)) (hB : 12*T^3 ≤ B)
    (he : Δ = 2*T^2/B)
    (h : (A:ℝ)/T < (A*ρ+2)*(1+2*Δ/ρ)) :
    ρ ≤ 24*T^3/((A:ℝ)*B) := by
  have hc : (A*ρ+2)*(1+2*Δ/ρ) ≤ 3*A*Δ+6*Δ/ρ := by
    have hstep : 1+2*Δ/ρ ≤ 3*Δ/ρ := by field_simp; linarith
    apply (mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (A:ℝ)*ρ+2)).trans_eq
    field_simp
    ring
  have hsmall : 3*A*Δ ≤ A/(2*T) := by
    rw [he]
    field_simp
    linarith
  have hlarge : A/(2*T) < 6*Δ/ρ := by
    linarith only [h.trans_le hc, hsmall, show (A:ℝ)/T = 2*(A/(2*T)) by ring]
  rw [he] at hlarge
  field_simp at hlarge ⊢
  linarith

/-- A dense set of hits forces a rational approximation with denominator
at most 2T and error controlled by the area of the rectangle. -/
theorem dense_hits (hT : 1 ≤ T) (hA : 2*T ≤ A) (hB : 12*T^3 ≤ B)
    (hs : s ⊆ Icc 1 A) (hcard : (A:ℝ)/T < s.card)
    (hh : ∀ a ∈ s, gap (a*θ) ≤ T/B) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 2*T ∧ ∃ h : ℤ, |(q:ℝ)*θ-h| ≤ 24*T^3/((A:ℝ)*B) := by
  have ht : 0 < T := by linarith
  have ha : 0 < (A:ℝ) := by linarith
  have hb : 0 < (B:ℝ) := lt_of_lt_of_le (by positivity) hB
  obtain ⟨i,hi,j,hj,hij,hsmall⟩ := close_pair hT hA hs hcard
  let q := j-i
  let h := round (j*θ) - round (i*θ)
  have hq : (q:ℝ) ≤ 2*T := by rwa [show (q:ℝ) = (j:ℝ)-i from Nat.cast_sub hij.le]
  refine ⟨q,by unfold q; omega,hq,h,?_⟩
  let ρ := |(q:ℝ)*θ-h|
  let Δ := 2*T^2/B
  have he : ρ ≤ 2*T/B := by
    dsimp [ρ, q, h]
    rw [Nat.cast_sub hij.le, Int.cast_sub, sub_mul, sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    exact (add_le_add (hh j hj) (hh i hi)).trans_eq (by ring)
  have hΔ : ρ ≤ Δ := by
    apply he.trans
    exact div_le_div_of_nonneg_right (by nlinarith) hb.le
  rcases (abs_nonneg ((q:ℝ)*θ-h)).eq_or_lt with hz | hρ
  · rw [← hz]
    positivity
  have hc : (s.card:ℝ) ≤ (A*ρ+2)*(1+2*Δ/ρ) := by
    have hs₀ (a : ℕ) (hu : a ∈ s) : 0 ≤ a*ρ ∧ a*ρ ≤ A*ρ := by
      exact ⟨mul_nonneg (Nat.cast_nonneg a) hρ.le,
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp (hs hu)).2) hρ.le⟩
    have hsep (i j : ℕ) (hij : i < j) : i*ρ+ρ ≤ j*ρ := by
      have hl : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
      have hstep := mul_le_mul_of_nonneg_right hl hρ.le
      simpa only [add_mul, one_mul] using hstep
    have hcount := near_integer_count (f := fun a : ℕ => a*ρ) (r := Δ) hρ
      (hρ.le.trans hΔ) (mul_nonneg ha.le hρ.le) hs₀
      (fun i _ j _ => hsep i j) (fun a hu => multiply_hits (h := h) hq (hh a hu))
    rwa [sub_zero] at hcount
  exact sharpen_count hρ hΔ ht ha hb hB rfl (hcard.trans_le hc)



/-- An unnormalized sum over positive shifts. -/
def kernel (s : Finset ℕ) (B : ℕ) (θ : ℝ) : ℂ :=
  ∑ a ∈ s, ∑ b ∈ Icc 1 B, phase ((b:ℝ)*(a*θ))

theorem norm_kernel_le (s : Finset ℕ) (B : ℕ) (θ : ℝ) :
    ‖kernel s B θ‖ ≤ (s.card:ℝ) * B := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ (B:ℝ) ?_).trans_eq
  · rw [nsmul_eq_mul]
  · intro a _
    apply (norm_sum_le _ _).trans
    simp [Nat.card_Icc]

private lemma sparse_hits (hT : 0 < T) (hB : 0 < (B:ℝ))
    (hs : s ⊆ Icc 1 A)
    (hcard : ((s.filter (fun a : ℕ => gap (a*θ) ≤ T/B)).card:ℝ) ≤ A/T) :
    ‖kernel s B θ‖ ≤ 2*A*B/T := by
  let P (a : ℕ) := gap (a*θ) ≤ T/B
  let F (a : ℕ) := ∑ b ∈ Icc 1 B, phase ((b:ℝ)*(a*θ))
  have hsmall (a : ℕ) (h : ¬P a) : ‖F a‖ ≤ B/T := by
    have hh : T/B ≤ gap (a*θ) := le_of_not_ge h
    have he : Icc 1 B = Ico 1 (B+1) := by ext i; simp only [mem_Icc,mem_Ico]; omega
    have hg : ‖F a‖ * (2 * gap (a*θ)) ≤ 1 := by
      unfold F
      rw [he]
      exact geom_interval _ _ _
    have hh' : T/B ≤ 2 * gap (a*θ) := by linarith [gap_nonneg (a*θ)]
    have hle := (mul_le_mul_of_nonneg_left hh' (norm_nonneg _)).trans hg
    field_simp at hle ⊢
    exact hle
  have hl : ‖∑ a ∈ s with P a, F a‖ ≤ A/T * B :=
    (norm_kernel_le _ _ _).trans (mul_le_mul_of_nonneg_right hcard hB.le)
  have hr : ‖∑ a ∈ s with ¬P a, F a‖ ≤ A * (B/T) := by
    refine (norm_sum_le _ _).trans ?_
    apply (sum_le_card_nsmul _ _ (B/T) fun a ha => hsmall a (mem_filter.mp ha).2).trans
    rw [nsmul_eq_mul]
    have h₀ : (s.filter (fun a => ¬P a)).card ≤ A := by
      simpa [Nat.card_Icc] using (card_filter_le s (fun a => ¬P a)).trans (card_le_card hs)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₀) (by positivity)
  change ‖∑ a ∈ s, F a‖ ≤ _
  rw [← sum_filter_add_sum_filter_not s P F]
  exact ((norm_add_le _ _).trans (add_le_add hl hr)).trans_eq (by ring)

/-- A large kernel can occur only in a narrow rational strip. -/
theorem kernel_alternative (hT : 1 ≤ T) (hA : 2*T ≤ A) (hB : 12*T^3 ≤ B)
    (hs : s ⊆ Icc 1 A) (θ : ℝ) :
    ‖kernel s B θ‖ ≤ 2*A*B/T ∨
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 2*T ∧ ∃ h : ℤ, |(q:ℝ)*θ-h| ≤ 24*T^3/((A:ℝ)*B) := by
  let hits := s.filter fun a : ℕ => gap (a*θ) ≤ T/B
  rcases le_or_gt (hits.card:ℝ) (A/T) with hsmall | hlarge
  · have ht : 0 < T := by linarith
    exact Or.inl (sparse_hits ht (lt_of_lt_of_le (by positivity) hB) hs hsmall)
  · exact Or.inr (dense_hits hT hA hB (fun _ hi => hs (mem_filter.mp hi).1)
      hlarge fun _ hi => (mem_filter.mp hi).2)

#print axioms geom_interval
#print axioms separated_count
#print axioms near_integer_count
#print axioms dense_hits
#print axioms kernel_alternative

end PrimeReduction.Cyclic
end
