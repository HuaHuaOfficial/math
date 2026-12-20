import ReciprocalSums.RayClassGroups.Support

/-!
# Doubling a genuine cyclic character without new ramification
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Ideal NumberField
open scoped Classical Pointwise
variable {a b u i z π : ZI} {j : ℕ} {Q : Ideal ZI}

theorem orient_at (hq : Q.IsPrime) (h₂ : (2:ZI)∈Q)
    (ha : (2:ZI)∣a*(1-a)) (hn : 1+2*a≠0) (hd : 1+2*a∣π^j)
    {s : GI} (he : u^2*(s • (1+2*a))=1+2*a) :
    ∃ b : ZI, b∈Q ∧ (2:ZI)∣b*(1-b) ∧ 1+2*b≠0 ∧ 1+2*b∣π^j ∧
      u^2*(s • (1+2*b))=1+2*b ∧ ∀ x : GI, x • a=a → x • b=b := by
  by_cases h : a∈Q
  · exact ⟨a,h,ha,hn,hd,he,fun _ t => t⟩
  have hb := (hq.mem_or_mem (Q.mem_of_dvd ha h₂)).resolve_left h
  have h₁ : 1+2*(-1-a)= -(1+2*a) := by ring
  refine ⟨-1-a,?_,?_,?_,?_,?_,?_⟩
  · rw [show -1-a=1-a-2 by ring]
    exact Q.sub_mem hb h₂
  · rw [show (-1-a)*(1-(-1-a))=a*(1-a)-2*(1+2*a) by ring]
    exact dvd_sub ha (dvd_mul_right _ _)
  · rw [h₁]
    exact neg_ne_zero.mpr hn
  · rwa [h₁,neg_dvd]
  · rw [h₁,smul_neg,mul_neg,he]
  intro x hx
  rw [smul_sub,smul_neg,smul_one,hx]

theorem two_in (Q : Ideal ZI) [CharP (ZI ⧸ Q) 2] : (2:ZI)∈Q := by
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_ofNat]
  exact CharP.cast_eq_zero (ZI ⧸ Q) 2

variable {H : Subgroup GI} [H.Normal] {n r k : ℕ} [hr : Fact r.Prime]
    {s : H} {φ : H →* Digit n} {c : GI}

set_option maxHeartbeats 500000 in
theorem double_supported (hr8 : r%8=1) (hdiv : 2^(n+1+1)∣r-1)
    (hi : i^2= -1) (hci : c • i= -i) (hc : c∉H) (hc₂ : c^2=1)
    (h₂ : ∀ g : GI, g∉H → c*g∈H) (ho : IsOpen (H:Set GI))
    (hπ : π∣(r:ZI)^k) (hφ : Continuous φ) (hs : φ s=Multiplicative.ofAdd 1)
    (hoff : Supported π φ)
    (ha : (2:ZI)∣a*(1-a)) (hn : 1+2*a≠0) (hd : 1+2*a∣π^j)
    (hu : u≠0) (he : u^2*(s.val • (1+2*a))=1+2*a)
    (hf : ∀ x : H, φ x=1 → x.val • a=a ∧ x.val • u=u)
    (ht : (∏ l ∈ Finset.range (2^n), s.val^l • u)= -1) (hn₂ : Even (2^n:ℕ)) :
    ∃ ψ : H →* Digit (n+1), Continuous ψ ∧ ψ s=Multiplicative.ofAdd 1 ∧
      Supported π ψ := by
  obtain ⟨Q,hQ,hQ'⟩ := prime_above Nat.prime_two
  obtain ⟨b,hb,ha',hn',hd',he',hf'⟩ := orient_at hQ (two_in Q) ha hn hd he
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) (1+2*b)
  have hz₀ : z≠0 := fun h => hn' (by rw [←hz,h,zero_pow (by decide : 2≠0)])
  have hz' : u^2*(s.val • z^2)=z^2 := by rw [hz,he']
  have hfix (x : H) (hx : φ x=1) : x.val • z^2=z^2 ∧ x.val • u=u := by
    obtain ⟨h₁,h₂⟩ := hf x hx
    exact ⟨by rw [hz,smul_add,smul_one,i_mul,hf' x.val h₁,
      show x.val • (2:ZI)=2 from i_nat _ 2],h₂⟩
  obtain ⟨ψ,hψ,hs',hψ'⟩ :=
    root_digit hφ hs hz₀ hu hz' hfix (full_turn hn₂ hz' ht)

  have hodd (x : H) (hx : OddOff π x.val) : ψ x=1 := by
    obtain ⟨P,hP,h2,hp,hh⟩ := hx
    have hv := hoff x ⟨P,hP,hp,hh⟩
    exact (hψ' x).mpr ⟨hv,odd_fixed hP h2 hh hp (show z^2∣π^j by rw [hz];exact hd')
      (hfix x hv).1⟩
  have at_two (x : H) (hx : AtInertia 2 x.val) : φ x=1 :=
    hoff x (inertia_off (by omega : ¬2∣r) hπ hx)
  have hq (x : H) (hx : InQ Q x.val) : ψ x=1 := by
    have hv := at_two x ⟨Q,hQ,hQ',hx⟩
    have hh := dyadic_select hQ (two_in Q) hx hi ha' hz (hf' _ (hf x hv).1)
    exact (hψ' x).mpr ⟨hv,hh.1 hb⟩
  have hdy (x : H) (hx : AtInertia 2 x.val) (hx' : x.val • i=i) : ψ x=1 := by
    have hv := at_two x hx
    obtain ⟨P,hP,h₂',hh⟩ := hx
    have h := dyadic_select hP (two_in P) hh hi ha' hz (hf' _ (hf x hv).1)
    apply (hψ' x).mpr
    refine ⟨hv,?_⟩
    by_cases hm : b∈P
    · exact h.1 hm
    have hr' := h.2 hm
    rw [i_mul,hx'] at hr'
    have hi' : i≠0 := by intro h0;rw [h0] at hi;norm_num at hi
    exact mul_left_cancel₀ hi' hr'
  exact ⟨ψ,hψ,hs',support_of_transfer hc hc₂ h₂ hodd hq
    (transfer_kills_two hr8 hdiv hi hci hc hc₂ h₂ ho hπ hψ hodd hdy)⟩

end ReciprocalSums.RayClassGroups
