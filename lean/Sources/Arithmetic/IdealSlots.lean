import AstraDegrees
import AstraDivisor

/-! Exact divisor majorant for the number of ideals in a quadratic norm fibre.
At every rational prime there are at most two prime ideal slots. Colouring one
slot red and the other blue gives an injection using just the red norm.
-/
open Finset UniqueFactorizationMonoid
open scoped Classical NumberField
noncomputable section
namespace AstraBuchstab.Fibre
variable {K : Type*} [Field K] [NumberField K]
local notation "A" => Ideal (𝓞 K)
local notation "N" => Ideal.absNorm

def slot (p : ℕ) (q : A) : Prop :=
  Prime q ∧ (p : 𝓞 K) ∈ q ∧ p ≤ N q

theorem slot_of_dvd {p : ℕ} (hp : p.Prime) {q : A} (hq : Prime q) (hd : p ∣ N q) :
    slot p q := by
  let _ : q.IsMaximal := (Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero
  obtain ⟨r,f,hf,hr,hrp,hen⟩ := Ideal.exists_prime_and_absNorm_eq_pow q
  rw [hen] at hd
  have he := (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow hd)
  subst r
  exact ⟨hq,hr,by rw [hen]; exact Nat.le_self_pow (by omega : f ≠ 0) _⟩

theorem prime_unique {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    {q : A} (hq : Prime q) (hd : p ∣ N q) (he : r ∣ N q) : p = r := by
  let _ : q.IsMaximal := (Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero
  obtain ⟨u,f,_,_,hu,hen⟩ := Ideal.exists_prime_and_absNorm_eq_pow q
  rw [hen] at hd he
  exact ((Nat.prime_dvd_prime_iff_eq hp hu).mp (hp.dvd_of_dvd_pow hd)).trans
    ((Nat.prime_dvd_prime_iff_eq hr hu).mp (hr.dvd_of_dvd_pow he)).symm

def pick (K : Type*) [Field K] [NumberField K] (p : ℕ) : Ideal (𝓞 K) :=
  if h : ∃ q : Ideal (𝓞 K), slot p q then h.choose else ⊥

def red (q : A) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ N q ∧ q = pick K p

theorem red_iff {p : ℕ} (hp : p.Prime) {q : A} (hq : Prime q) (hd : p ∣ N q) :
    red q ↔ q = pick K p := by
  constructor
  · rintro ⟨r,hr,he,h⟩
    rwa [prime_unique hr hp hq he hd] at h
  · exact fun he => ⟨p,hp,hd,he⟩

theorem same_slot (hK : Module.finrank ℚ K = 2)
    {p : ℕ} (hp : p.Prime) {q r : A} (hq : Prime q) (hr : Prime r)
    (hd : p ∣ N q) (he : p ∣ N r) (hc : red q ↔ red r) : q = r := by
  rw [red_iff hp hq hd,red_iff hp hr he] at hc
  by_cases h : q = pick K p
  · exact h.trans (hc.mp h).symm
  have h' : r ≠ pick K p := mt hc.mpr h
  by_contra hne
  have hx := slot_of_dvd hp hq hd
  have hy := slot_of_dvd hp hr he
  have hz : slot p (pick K p) := by
    have hex : ∃ x : A, slot p x := ⟨q,hx⟩
    rw [pick,dite_eq_left hex]
    exact hex.choose_spec
  let t : Finset A := {q,r,pick K p}
  have ht : ∀ x ∈ t, slot p x := by
    intro x hxt
    simp only [t,mem_insert,mem_singleton] at hxt
    rcases hxt with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hs : t ⊆ overSet t p := fun x hxt => mem_overSet.mpr ⟨hxt,(ht x hxt).2⟩
  have hm := (card_le_card hs).trans (overSet_card t (fun x hx => (ht x hx).1) hp)
  have hh : t.card = 3 := by simp [t,hne,h,h']
  rw [hh,NumberField.RingOfIntegers.rank,hK] at hm
  omega

end AstraBuchstab.Fibre
#check AstraBuchstab.Fibre.same_slot
#print axioms AstraBuchstab.Fibre.same_slot
