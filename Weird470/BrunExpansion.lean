module

public import Weird470.BrunBlocks

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

variable {M R n d q : ℕ}

def codes (P : Finset ℕ) := P.powerset.image rad

def encode (P : Finset ℕ) (u : Coeff) (d : ℕ) : ℝ :=
  if d ∈ codes P then u d.primeFactors else 0

lemma factors (hp : primeSet P) : (rad P).primeFactors = P := Nat.primeFactors_prod hp

lemma squarefree (hp : primeSet P) : Squarefree (rad P) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i hi j hj hij => ?_)
    fun i hi => (hp i hi).squarefree
  change IsRelPrime i j
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hp _ hi) (hp _ hj)).mpr hij

lemma rad_dvd (ht : T ⊆ P) : rad T ∣ rad P := prod_dvd_prod_of_subset _ _ _ ht

lemma dvd_rad_iff (hp : primeSet P) (ht : primeSet T) :
    rad T ∣ rad P ↔ T ⊆ P := by
  refine ⟨fun h => ?_,rad_dvd⟩
  simpa only [factors hp,factors ht] using Nat.primeFactors_mono h (rad_pos hp).ne'

lemma code_iff (hp : primeSet P) : d ∈ codes P ↔ d ∣ rad P := by
  constructor
  · intro h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    exact rad_dvd (mem_powerset.mp hS)
  · intro hd
    have hsf := (squarefree hp).squarefree_of_dvd hd
    have he : rad d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hsf
    have ht := Nat.primeFactors_mono hd (rad_pos hp).ne'
    rw [factors hp] at ht
    exact mem_image.mpr ⟨_,mem_powerset.mpr ht,he⟩

lemma encode_rad (hp : primeSet P) (hs : S ⊆ P) :
    encode P u (rad S) = u S := by
  rw [encode,ite_eq_left ((code_iff hp).mpr (rad_dvd hs)), factors (hp.sub hs)]

lemma encode_support (hp : primeSet P) (hs : supported P u M) (hd : encode P u d ≠ 0) :
    d ∈ Icc 1 M ∧ d ∈ codes P := by
  have h : d ∈ codes P := by
    by_contra he
    exact hd (ite_eq_right he)
  rcases mem_image.mp h with ⟨S,hS,rfl⟩
  have ht := mem_powerset.mp hS
  rw [encode_rad hp ht] at hd
  exact ⟨mem_Icc.mpr ⟨rad_pos (hp.sub ht),hs _ ht hd⟩,h⟩

lemma encode_twist (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R)
    (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 R, encode P u d * f d) = ∑ S ∈ P.powerset, u S * f (rad S) := by
  have hi : Set.InjOn rad ↑P.powerset := by
    intro S h T h' he
    simpa only [factors (hp.sub (mem_powerset.mp h)),
      factors (hp.sub (mem_powerset.mp h'))] using congrArg Nat.primeFactors he
  have hc : (∑ d ∈ Icc 1 R, encode P u d * f d) = ∑ d ∈ codes P, encode P u d * f d := by
    apply sum_congr_of_eq_on_inter
    · intro d hd hn
      rw [encode,ite_eq_right hn,zero_mul]
    · intro d hd hn
      by_cases h : encode P u d = 0
      · rw [h,zero_mul]
      · have hd' := mem_Icc.mp (encode_support hp hs h).1
        exact (hn (mem_Icc.mpr ⟨hd'.1,hd'.2.trans hm⟩)).elim
    · intros; rfl
  rw [hc,codes,sum_image hi]
  exact sum_congr rfl fun S hS => by rw [encode_rad hp (mem_powerset.mp hS)]

lemma encode_mass (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R)
    (hC : 0 ≤ C) (hu : ∀ S ⊆ P, |u S| ≤ C) :
    ∑ d ∈ Icc 1 R, |encode P u d| ≤ M*C := by
  have he : ∑ d ∈ Icc 1 R, |encode P u d| = ∑ d ∈ Icc 1 M, |encode P u d| := by
    symm
    refine sum_subset (Icc_subset_Icc_right hm) ?_
    intro d _ hd
    rw [abs_eq_zero]
    exact by_contra fun h => hd (encode_support hp hs h).1
  rw [he]
  apply le_trans (b:=∑ _ ∈ Icc 1 M, C)
  · apply sum_le_sum
    intro d _
    by_cases h : d ∈ codes P
    · obtain ⟨S,hS,rfl⟩ := mem_image.mp h
      rw [encode_rad hp (mem_powerset.mp hS)]
      exact hu _ (mem_powerset.mp hS)
    · rw [encode,ite_eq_right h,abs_zero]
      exact hC
  · simp

def flag (n p : ℕ) : ℝ := if p ∣ n then 1 else 0

lemma flag_reach (P : Finset ℕ) (n : ℕ) : reach P (flag n) := by
  intro p _
  unfold flag
  split <;> norm_num

lemma prod_flag (hp : primeSet P) (n : ℕ) :
    ∏ p ∈ P, flag n p = if rad P ∣ n then (1:ℝ) else 0 := by
  by_cases h : rad P ∣ n
  · rw [ite_eq_left h]
    exact prod_eq_one (fun p hs => ite_eq_left (dvd_trans (dvd_prod_of_mem (fun q => q) hs) h))
  · rw [ite_eq_right h]
    have hu : ¬∀ p ∈ P, p ∣ n :=
      fun ha => h (Finset.prod_primes_dvd _ (fun p hs => (hp p hs).prime) ha)
    push Not at hu
    obtain ⟨p,hs,hn⟩ := hu
    exact prod_eq_zero hs (ite_eq_right hn)

lemma aim_flag (z n : ℕ) : aim z.primesLE (flag n) = rho z n := by
  unfold rho
  split
  · rename_i h
    apply prod_eq_one
    intro p hp
    obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp hp
    rw [flag,ite_eq_right (h p hp' hl),sub_zero]
  · rename_i h
    unfold Rough at h
    push Not at h
    obtain ⟨p,hp,hl,hpn⟩ := h
    exact prod_eq_zero (Nat.mem_primesLE.mpr ⟨hl,hp⟩) (by rw [flag,ite_eq_left hpn,sub_self])

lemma encode_value (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R) (n : ℕ) :
    divisorSum R (encode P u) n = ev P u (flag n) := by
  have he := encode_twist hp hs hm (flag n)
  refine Eq.trans ?_ (he.trans ?_)
  · simp [divisorSum,sum_filter,flag,mul_ite]
  · exact sum_congr rfl (fun S hS => by rw [prod_flag (hp.sub (mem_powerset.mp hS))]; rfl)

lemma encode_mean (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R) :
    average R (encode P u) = mean P u := by
  have he := encode_twist hp hs hm reci
  simp only [mean,ev,prod_reci]
  simpa only [average,reci,← mul_div_assoc,mul_one] using he

lemma encode_spec (hp : primeSet P) (hs : supported P u M) (hm : M ≤ R)
    (ht : T ⊆ P) :
    atDenom R (encode P u) (rad T) = spec P u T := by
  have he := encode_twist hp hs hm (fun d => if rad T ∣ d then 1/(d:ℝ) else 0)
  refine Eq.trans ?_ (he.trans ?_)
  · simp [atDenom,sum_filter,mul_ite,div_eq_mul_inv]
  · apply sum_congr rfl
    intro S hS
    rw [prod_reci]
    simp [dvd_rad_iff (hp.sub (mem_powerset.mp hS)) (hp.sub ht),subcoef,ite_mul,mul_ite]


end Brun
end Erdos470.Elementary
end
