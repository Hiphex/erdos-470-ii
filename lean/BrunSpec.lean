import BrunMean

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

def rad (S : Finset ℕ) := ∏ p ∈ S, p
def subcoef (u : Coeff) (T : Finset ℕ) : Coeff := fun S => if T ⊆ S then u S else 0
def spec (P : Finset ℕ) (u : Coeff) (T : Finset ℕ) := mean P (subcoef u T)
def base : ℝ := exp 48
def regular (P : Finset ℕ) (u : Coeff) : Prop :=
  ∀ T ⊆ P, |spec P u T| * rad T ≤ base ^ T.card * mean P u

lemma base_ge : 1 ≤ base := one_le_exp (by norm_num)
lemma base_pos : 0 < base := zero_lt_one.trans_le base_ge

lemma rad_pos (hp : primeSet P) : 0 < rad P :=
  prod_pos fun p hp' => (hp p hp').pos

lemma rad_union (h : Disjoint P Q) : rad (P ∪ Q) = rad P * rad Q := prod_union h

lemma prod_reci (T : Finset ℕ) : (∏ p ∈ T, reci p) = 1/(rad T:ℝ) := by
  simp only [reci,rad, prod_div_distrib,prod_const_one,Nat.cast_prod]

lemma spec_empty (P : Finset ℕ) (u : Coeff) : spec P u ∅ = mean P u := by
  simp [spec,mean,ev,subcoef]

lemma spec_tensor (h : Disjoint P Q) (ht : T ⊆ P ∪ Q) (u v : Coeff) :
    spec (P ∪ Q) (tensor P Q u v) T = spec P u (T ∩ P) * spec Q v (T ∩ Q) := by
  unfold spec
  rw [← mean_union h]
  congr 1
  funext S
  have hf : T ⊆ S ↔ T ∩ P ⊆ S ∩ P ∧ T ∩ Q ⊆ S ∩ Q := by
    constructor
    · exact fun hs => ⟨inter_subset_inter hs Subset.rfl, inter_subset_inter hs Subset.rfl⟩
    · rintro ⟨ha,hb⟩
      rw [← split_parts ht]
      exact union_subset (ha.trans inter_subset_left) (hb.trans inter_subset_left)
  simp only [subcoef,tensor,hf]
  split_ifs <;> simp_all

lemma full_spec_bounded (hp : primeSet P) (hu : ∀ S ⊆ P, |u S| ≤ 1) (T : Finset ℕ) :
    |spec P u T| ≤ spec P (fun _ => 1) T := by
  unfold spec mean ev
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro S hS
  have hx : 0 ≤ ∏ p ∈ S, reci p :=
    prod_nonneg fun p hi => (hp.reach _ (mem_powerset.mp hS hi)).1
  rw [abs_mul,abs_of_nonneg hx]
  apply mul_le_mul_of_nonneg_right _ hx
  unfold subcoef
  split
  · exact hu _ (mem_powerset.mp hS)
  · exact le_of_eq abs_zero

lemma spec_self (T : Finset ℕ) :
    spec T (fun _ => 1) T = 1/(rad T:ℝ) := by
  unfold spec mean ev
  rw [sum_eq_single_of_mem T (mem_powerset.mpr Subset.rfl)]
  · simp [subcoef,prod_reci]
  intro S hS hne
  have hn : ¬ T ⊆ S := fun h => hne (Subset.antisymm (mem_powerset.mp hS) h)
  simp [subcoef,hn]

lemma mean_one (hc : controlled P) : mean P (fun _ => 1) ≤ exp 16 := by
  have h := prod_exponential hc 0
  simpa only [exp_zero,one_mul,mul_one,prod_one_add,mean,ev] using h

lemma spec_one (ht : T ⊆ P) :
    spec P (fun _ => 1) T = 1/(rad T:ℝ) * mean (P \ T) (fun _ => 1) := by
  have hd : Disjoint T (P \ T) := disjoint_sdiff_self_right
  have he := spec_tensor hd (show T ⊆ T ∪ (P \ T) from subset_union_left)
    (fun _ => 1) (fun _ => 1)
  rw [union_sdiff_of_subset ht, inter_self, disjoint_iff_inter_eq_empty.mp hd, spec_self,
    spec_empty] at he
  have ht' : tensor T (P \ T) (fun _ => 1) (fun _ => 1) = fun _ => 1 := by
    funext S
    simp [tensor]
  rw [ht'] at he
  exact he

lemma regular_block (hp : primeSet P) (hc : controlled P) (hb : Bracket P u v)
    (hu : ∀ S ⊆ P, |u S| ≤ 1) : regular P u := by
  have hh := (hb.bounds hp).1
  intro T ht
  by_cases he : T = ∅
  · subst T
    simp [spec_empty,abs_of_nonneg (hp.nonneg.trans hh),rad]
  have ht' : controlled (P \ T) :=
    le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun p _ _ => by unfold reci; positivity)) hc
  have hr : (0:ℝ) < rad T := by exact_mod_cast rad_pos (hp.sub ht)
  have h1 : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  calc
    _ ≤ spec P (fun _ => 1) T * rad T :=
      mul_le_mul_of_nonneg_right (full_spec_bounded hp hu _) hr.le
    _ = mean (P \ T) (fun _ => 1) := by rw [spec_one ht]; field_simp
    _ ≤ exp 16 := mean_one ht'
    _ = base * exp (-32) := by rw [base,← exp_add]; norm_num
    _ ≤ _ := mul_le_mul (le_self_pow₀ base_ge h1.ne') ((density_lower hp hc).trans hh)
        (exp_pos _).le (zero_le_one.trans (one_le_pow₀ base_ge))

lemma regular.join (h : Disjoint P Q) (hu : regular P u) (hv : regular Q v)
    (hp : 0 ≤ mean P u) :
    regular (P ∪ Q) (tensor P Q u v) := by
  intro T ht
  have hd := disjoint_parts h T
  have he : rad T = rad (T ∩ P) * rad (T ∩ Q) := by
    rw [← rad_union hd, split_parts ht]
  have hc : T.card = (T ∩ P).card + (T ∩ Q).card := by
    rw [← card_union_of_disjoint hd,split_parts ht]
  rw [spec_tensor h ht,mean_union h,he,hc,Nat.cast_mul,abs_mul,pow_add, mul_mul_mul_comm,
    mul_mul_mul_comm (base^_) (base^_)]
  have hb := base_pos
  exact mul_le_mul (hu _ inter_subset_right) (hv _ inter_subset_right)
    (by positivity) (by positivity)

lemma trunc_bound (N : ℕ) (S : Finset ℕ) : |trunc N S| ≤ 1 := by
  unfold trunc
  split
  · rw [abs_pow]
    simp
  · norm_num

lemma slice_bound (N : ℕ) (S : Finset ℕ) : |slice N S| ≤ 1 := by
  unfold slice
  split <;> norm_num

#print axioms regular_block
#print axioms regular.join

end Brun
end Erdos470.Elementary
end
