import AstraIdealSlots

/-! A monochrome product is determined by its norm. -/
open Finset UniqueFactorizationMonoid
open scoped Classical NumberField
noncomputable section
namespace AstraBuchstab.Fibre
variable {K : Type*} [Field K] [NumberField K]
local notation "A" => Ideal (𝓞 K)
local notation "N" => Ideal.absNorm

theorem factor_dvd {p : ℕ} (hp : p.Prime) (t : Multiset A) (h : p ∣ N t.prod) :
    ∃ q ∈ t, p ∣ N q := by
  induction t using Multiset.induction_on with
  | empty => simp [hp.not_dvd_one] at h
  | @cons q t ih =>
    rw [Multiset.prod_cons,map_mul] at h
    rcases hp.dvd_mul.mp h with h|h
    · exact ⟨q,Multiset.mem_cons_self _ _,h⟩
    obtain ⟨r,hr,he⟩ := ih h
    exact ⟨r,Multiset.mem_cons.mpr (.inr hr),he⟩

theorem monochrome (hK : Module.finrank ℚ K = 2) (C : Prop)
    (s t : Multiset A) (hs : ∀ q ∈ s, Prime q ∧ (red q ↔ C))
    (ht : ∀ q ∈ t, Prime q ∧ (red q ↔ C))
    (h : N s.prod = N t.prod) : s.prod = t.prod := by
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    rw [Multiset.prod_zero,map_one] at h
    rw [Multiset.prod_zero,Ideal.absNorm_eq_one_iff.mp h.symm,Ideal.one_eq_top]
  | @cons q s ih =>
    obtain ⟨hq,hcol⟩ := hs q (Multiset.mem_cons_self _ _)
    let _ : q.IsMaximal := (Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero
    obtain ⟨p,f,hf,_,hp,hen⟩ := Ideal.exists_prime_and_absNorm_eq_pow q
    have hd : p ∣ N q := by rw [hen]; exact dvd_pow_self _ (by omega)
    rw [Multiset.prod_cons,map_mul] at h
    obtain ⟨r,hr,he⟩ := factor_dvd hp t (by rw [← h]; exact hd.trans (dvd_mul_right _ _))
    have hh := same_slot hK hp hq (ht r hr).1 hd he (hcol.trans (ht r hr).2.symm)
    subst r
    obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hr
    rw [Multiset.prod_cons,map_mul] at h
    have hm := Nat.eq_of_mul_eq_mul_left (show 0 < N q by rw [hen]; exact pow_pos hp.pos _) h
    rw [Multiset.prod_cons,Multiset.prod_cons,
      ih u (fun x hx => hs x (Multiset.mem_cons.mpr (.inr hx)))
        (fun x hx => ht x (Multiset.mem_cons.mpr (.inr hx))) hm]

def chunk (C : Prop) (x : A) :=
  ((normalizedFactors x).filter fun q => (red q ↔ C)).prod

theorem chunk_inj (hK : Module.finrank ℚ K = 2) (C : Prop) {x y : A}
    (he : N (chunk C x) = N (chunk C y)) : chunk C x = chunk C y := by
  apply monochrome hK C _ _ _ _ he
  · exact fun q hq => ⟨prime_of_normalized_factor q (Multiset.mem_filter.mp hq).1,
      (Multiset.mem_filter.mp hq).2⟩
  · exact fun q hq => ⟨prime_of_normalized_factor q (Multiset.mem_filter.mp hq).1,
      (Multiset.mem_filter.mp hq).2⟩

theorem chunks {x : A} (hx : x ≠ 0) : chunk True x * chunk False x = x := by
  classical
  unfold chunk
  simp only [iff_true,iff_false,← Multiset.prod_add]
  rw [Multiset.filter_add_not]
  exact Ideal.prod_normalizedFactors_eq_self hx

theorem chunk_dvd {x : A} (hx : N x ≠ 0) : N (chunk True x) ∣ N x := by
  have h0 : x ≠ 0 := fun he => hx (by rw [he,map_zero])
  exact map_dvd N ⟨_,(chunks h0).symm⟩

theorem chunk_code (hK : Module.finrank ℚ K = 2) {x y : A}
    (hx : N x ≠ 0) (he : N x = N y)
    (hc : N (chunk True x) = N (chunk True y)) : x = y := by
  have h0 : x ≠ 0 := fun h => hx (by rw [h,map_zero])
  have h1 : y ≠ 0 := fun h => hx (by rw [he,h,map_zero])
  have h2 : N (chunk True x) * N (chunk False x) =
      N (chunk True y) * N (chunk False y) := by
    rw [← map_mul,← map_mul,chunks h0,chunks h1,he]
  have hp : 0 < N (chunk True x) := Nat.pos_of_ne_zero fun h =>
    hx ((zero_dvd_iff.mp (h ▸ chunk_dvd hx : 0 ∣ N x)))
  rw [← hc] at h2
  have h3 := Nat.eq_of_mul_eq_mul_left hp h2
  exact (chunks h0).symm.trans (by rw [chunk_inj hK True hc, chunk_inj hK False h3, chunks h1])

theorem quadratic_norm_fibre (hK : Module.finrank ℚ K = 2) (s : Finset A)
    {n : ℕ} (hn : n ≠ 0) :
    (s.filter (fun x => N x = n)).card ≤ n.divisors.card := by
  apply card_le_card_of_injOn (fun x => N (chunk True x))
  · intro x hx
    have hm := (mem_filter.mp hx).2
    exact Nat.mem_divisors.mpr ⟨hm ▸ chunk_dvd (hm ▸ hn : N x ≠ 0),hn⟩
  · intro x hx y hy he
    have hm := (mem_filter.mp hx).2
    exact chunk_code hK (hm ▸ hn) (hm.trans (mem_filter.mp hy).2.symm) he

end AstraBuchstab.Fibre
#check AstraBuchstab.Fibre.quadratic_norm_fibre
#print axioms AstraBuchstab.Fibre.monochrome
#print axioms AstraBuchstab.Fibre.chunk_code
#print axioms AstraBuchstab.Fibre.quadratic_norm_fibre
