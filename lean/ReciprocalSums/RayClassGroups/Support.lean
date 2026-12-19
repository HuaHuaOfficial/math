import ReciprocalSums.RayClassGroups.Adjust
import ReciprocalSums.RayClassGroups.Transfer

/-!
# Removing both dyadic primes from a one-sided lift

All inertia outside the designated prime is killed. The key input at two
is the single congruence at one specified prime over two.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Ideal NumberField MulAction
open scoped Classical Pointwise Topology
variable {H : Subgroup GI} [H.Normal] {n r k : ℕ} {i π : ZI} {c : GI}

def Supported (π : ZI) (χ : H →* Digit n) : Prop :=
  ∀ x : H, Off π x.val → χ x=1

omit [H.Normal] in
theorem inertia_off {p : ℕ} (hp : ¬p∣r) (hπ : π∣(r:ZI)^k)
    {g : GI} (hg : AtInertia p g) : Off π g := by
  obtain ⟨Q,hQ,hc,he⟩ := hg
  refine ⟨Q,hQ,?_,he⟩
  intro h
  apply hp
  rw [←CharP.cast_eq_zero_iff (ZI ⧸ Q) p,←map_natCast (Ideal.Quotient.mk _),
    Ideal.Quotient.eq_zero_iff_mem]
  exact hQ.mem_of_pow_mem _ (Q.mem_of_dvd hπ h)

def OddOff (π : ZI) (g : GI) : Prop :=
  ∃ Q : Ideal ZI, Q.IsPrime ∧ (2:ZI)∉Q ∧ π∉Q ∧ InQ Q g

theorem inertia_odd {p : ℕ} (hp : ¬p∣r) (h₂ : ¬p∣2) (hπ : π∣(r:ZI)^k)
    {g : GI} (hg : AtInertia p g) : OddOff π g := by
  obtain ⟨Q,hQ,hc,he⟩ := hg
  have hm (m : ℕ) (hn : ¬p∣m) : (m:ZI)∉Q := by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff _ p]
    exact hn
  exact ⟨Q,hQ,hm 2 h₂,fun h => hm r hp (hQ.mem_of_pow_mem _ (Q.mem_of_dvd hπ h)),he⟩

variable [hr : Fact r.Prime] {ψ : H →* Digit n}

theorem transfer_kills_two (hr8 : r%8=1) (hdiv : 2^(n+1)∣r-1)
    (hi : i^2= -1) (hci : c • i= -i) (hc : c∉H) (hc₂ : c^2=1)
    (h₂ : ∀ g : GI, g∉H → c*g∈H) (ho : IsOpen (H:Set GI))
    (hπ : π∣(r:ZI)^k) (hψ : Continuous ψ)
    (hodd : ∀ x : H, OddOff π x.val → ψ x=1)
    (hdy : ∀ x : H, AtInertia 2 x.val → x.val • i=i → ψ x=1) :
    ∀ g : GI, AtInertia 2 g → transfer hc hc₂ h₂ ψ g=1 := by
  have sqmem (g : GI) (hg : g∉H) : g^2∈H := by
    have hgg : g*c⁻¹ ∈ H := by
      have h := (inferInstance : H.Normal).conj_mem _ (h₂ g hg) c
      rwa [←mul_assoc,←sq,hc₂,one_mul] at h
    simpa only [mul_assoc,inv_mul_cancel_left,sq] using H.mul_mem hgg (h₂ g hg)
  apply remove_dyadic hr8 hdiv hi hci hc₂ _
    (transfer_continuous hc hc₂ h₂ ψ ho hψ) (transfer_c _ _ _ _)
  · intro p hp hne h2 g hg
    have h := mt (Nat.prime_dvd_prime_iff_eq hp hr.out).mp hne
    by_cases hH : g∈H
    · rw [transfer_in _ _ _ _ hH]
      exact (congrArg₂ (·*·) (hodd _ (inertia_odd h h2 hπ hg))
        (hodd _ (inertia_odd h h2 hπ (at_conj hg c)))).trans (one_mul _)
    rw [transfer_out _ _ _ _ hH (sqmem g hH)]
    exact hodd _ (inertia_odd h h2 hπ hg.sq)

  intro g hg he
  by_cases hH : g∈H
  · rw [transfer_in _ _ _ _ hH]
    exact (congrArg₂ (·*·) (hdy _ hg he)
      (hdy _ (at_conj hg c) (fixed_conj hi he c))).trans (one_mul _)
  rw [transfer_out _ _ _ _ hH (sqmem g hH)]
  exact hdy _ hg.sq (by change g^2 • i=i;rw [sq,mul_smul,he,he])

omit hr in
theorem support_of_transfer (hc : c∉H) (hc₂ : c^2=1)
    (h₂ : ∀ g : GI, g∉H → c*g∈H) {Q : Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) 2]
    (hodd : ∀ x : H, OddOff π x.val → ψ x=1)
    (hq : ∀ x : H, InQ Q x.val → ψ x=1)
    (ht : ∀ g : GI, AtInertia 2 g → transfer hc hc₂ h₂ ψ g=1) :
    Supported π ψ := by
  rintro x ⟨P,hP,hπ,he⟩
  by_cases hh : (2:ZI)∈P
  · have hx : AtInertia 2 x.val := ⟨P,hP,char_two P hh,he⟩
    obtain ⟨u,hu⟩ := move_inertia (Q:=Q) hx
    by_cases hH : u∈H
    · exact (character_conj ψ ⟨u,hH⟩ x).symm.trans (hq _ hu)
    have h := ht x.val hx
    rw [transfer_any hc hc₂ h₂ ψ x.property hH] at h
    change ψ x*ψ (adj H u x)=1 at h
    rw [hq (adj H u x) hu,mul_one] at h
    exact h
  exact hodd x ⟨P,hP,hh,hπ,he⟩

end ReciprocalSums.RayClassGroups
