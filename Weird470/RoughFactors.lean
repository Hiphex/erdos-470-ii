module

public import Weird470.Elementary

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary

variable {a b δ : ℝ} {n m q z X : ℕ}

lemma Rough.of_dvd (h : Rough z n) (hd : m ∣ n) : Rough z m :=
  fun p hp hz hpm => h p hp hz (dvd_trans hpm hd)

lemma Rough.mono (h : Rough z n) (hz : q ≤ z) : Rough q n :=
  fun p hp hm => h p hp (hm.trans hz)

lemma Rough.mul (hn : Rough z n) (hm : Rough z m) : Rough z (n*m) :=
  fun p hp hz hd => (hp.dvd_mul.mp hd).elim (hn p hp hz) (hm p hp hz)

lemma rough_one (z : ℕ) : Rough z 1 :=
  fun _ hp _ => hp.not_dvd_one

lemma rough_prod {α : Type*} {s : Finset α} {f : α → ℕ} (h : ∀ i ∈ s, Rough z (f i)) :
    Rough z (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rough_one z
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun i h' => h i (mem_insert_of_mem h')))

lemma divisors_mul_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p*n).divisors.card ≤ 2*n.divisors.card := by
  let T := n.divisors.image (fun d => p*d)
  have hs : (p*n).divisors ⊆ n.divisors ∪ T := by
    intro d hd
    obtain ⟨h,h0⟩ := Nat.mem_divisors.mp hd
    have hn0 : n ≠ 0 := fun he => h0 (by rw [he,mul_zero])
    obtain ⟨v,hv⟩ := h
    have hh : p ∣ d*v := hv ▸ dvd_mul_right _ _
    rcases hp.dvd_mul.mp hh with h₁|h₁
    · obtain ⟨a,rfl⟩ := h₁
      rw [mul_assoc] at hv
      exact mem_union_right _ (mem_image.mpr ⟨a,Nat.mem_divisors.mpr
        ⟨⟨v,Nat.eq_of_mul_eq_mul_left hp.pos hv⟩,hn0⟩,rfl⟩)
    · obtain ⟨a,rfl⟩ := h₁
      rw [mul_left_comm d] at hv
      exact mem_union_left _ (Nat.mem_divisors.mpr ⟨⟨a,Nat.eq_of_mul_eq_mul_left hp.pos hv⟩,hn0⟩)
  have hT : T.card ≤ n.divisors.card := card_image_le
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

theorem Rough.card_bound (h : Rough z n) (k : ℕ) (hk : n < (z+1)^k) :
    n.divisors.card ≤ 2^k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hk
    rw [show n = 0 by omega]
    simp
  | succ k ih =>
    by_cases h0 : n = 0
    · simp [h0]
    by_cases h1 : n = 1
    · simp only [h1, Nat.divisors_one, card_singleton]
      exact Nat.one_le_pow _ _ (by decide)
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
    have hzp : z+1 ≤ p := by
      by_contra! hlt
      exact h p hp (by omega) hpn
    obtain ⟨m,rfl⟩ := hpn
    have hm : Rough z m := h.of_dvd (dvd_mul_left _ _)
    have hm' : m < (z+1)^k := by
      apply Nat.lt_of_mul_lt_mul_left (a := z+1)
      rw [pow_succ'] at hk
      exact (Nat.mul_le_mul_right _ hzp).trans_lt hk
    rw [pow_succ']
    exact (divisors_mul_prime hp _).trans (Nat.mul_le_mul_left _ (ih hm hm'))

theorem divisor_bound (hδ : 0 < δ) (b : ℝ) :
    ∃ C : ℕ, ∀ X : ℕ, 2 ≤ X → ∀ n : ℕ,
    (n:ℝ) ≤ (X:ℝ)^b → Rough ⌊(X:ℝ)^δ⌋₊ n → n.divisors.card ≤ C := by
  obtain ⟨k,hk⟩ := exists_nat_gt (b/δ)
  refine ⟨2^k,fun X hX n hn h => h.card_bound k ?_⟩
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hkk := (div_lt_iff₀ hδ).mp hk
  have h0 := rpow_lt_rpow_of_exponent_lt hx hkk
  rw [mul_comm (k:ℝ),Real.rpow_mul_natCast (by positivity)] at h0
  have h1 := pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one ((X:ℝ)^δ)).le k
  exact_mod_cast hn.trans_lt (h0.trans_le h1)

theorem rho_nonneg (z n : ℕ) : 0 ≤ rho z n := by
  unfold rho
  split <;> norm_num

theorem rho_le_one (z n : ℕ) : rho z n ≤ 1 := by
  unfold rho
  split <;> norm_num

theorem rho_mono (h : q ≤ z) (n : ℕ) : rho z n ≤ rho q n := by
  unfold rho
  split
  · rename_i hh
    rw [ite_eq_left (hh.mono h)]
  · split <;> norm_num

theorem rho_sum (x T z : ℕ) :
    (∑ n ∈ Ioc x (x+T), rho z n) = ((UpperSieve.sifted x T z).card:ℝ) := by
  classical
  unfold rho
  rw [← sum_filter (p:=Rough z) (f:=fun _ => (1:ℝ)),sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem rho_upper (x : ℕ) {T : ℕ} (hq : 1 ≤ q) (hz : q ≤ z) (hT : q^4 ≤ T) :
    (∑ n ∈ Ioc x (x+T), rho z n) ≤ 4*T/log ((q:ℝ)+1) := by
  refine (sum_le_sum (fun i _ => rho_mono hz i)).trans ?_
  rw [rho_sum]
  exact UpperSieve.sifted_card_le x hq hT

theorem rho_at_scale (x : ℕ) {T : ℕ} (hX : 2 ≤ X) (ha : 0 < a)
    (hδ : a ≤ δ) (hT : (X:ℝ)^(4*a) ≤ T) :
    (∑ n ∈ Ioc x (x+T), rho ⌊(X:ℝ)^δ⌋₊ n) ≤ 4*T/(a*log (X:ℝ)) := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  let v := (X:ℝ)^a
  have h1 : 1 ≤ v := Real.one_le_rpow hx.le ha.le
  have h2 : ⌊v⌋₊ ≤ ⌊(X:ℝ)^δ⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le hδ)
  have h3 : ⌊v⌋₊^4 ≤ T := by
    have he : ((⌊v⌋₊:ℝ))^4 ≤ T := by
      apply (pow_le_pow_left₀ (by positivity) (Nat.floor_le (zero_le_one.trans h1)) 4).trans
      rw [mul_comm, ← Nat.cast_ofNat (n:=4) (R:=ℝ), Real.rpow_mul_natCast (by positivity)] at hT
      exact hT
    exact_mod_cast he
  apply (rho_upper x (Nat.floor_pos.mpr h1) h2 h3).trans
  have hp := Real.log_pos hx
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [← Real.log_rpow (by positivity)]
  exact Real.log_le_log (by positivity) (Nat.lt_floor_add_one v).le


end Erdos470.Elementary
end
