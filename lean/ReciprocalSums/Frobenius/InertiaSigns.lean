import ReciprocalSums.Frobenius.InertiaMany

/-! A simultaneous sign choice in the kernel of every character of
    Q(Δ) unramified outside two. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction
open scoped Classical Pointwise commutatorElement
variable {d : ℕ} {Δ w t : ZI}

structure Signs (Δ w t : ZI) (S : Finset ℕ) (g : GI) : Prop where
  kernel : g ∈ dyadicKernel (base Δ)
  tame : g • t= -t
  ramified : g • w= -w
  flips : ∀ q ∈ S, ∀ x : ZI, x^2=(q:ZI) → g • x= -x

theorem second_switch (hd : d.Prime) (ho : ¬d∣2) (hΔ : Δ^2= -(d:ZI))
    (hw : w^2=Δ) (ht : t^4=2) :
    ∃ g ∈ dyadicKernel (base Δ), g • t= -t ∧ g • w= -w ∧
      ∀ q : ℕ, ∀ x : ZI, x^2=(q:ZI) → g • x=x := by
  obtain ⟨i,hi⟩ := ZI_pow (p:=2) (-1)
  have hs : (t^2)^2=2 := by rw [← pow_mul];exact ht
  obtain ⟨u,hu,hdu,hui,_⟩ := inertia_delta hd ho hΔ hi hs
  obtain ⟨v,hv,hvt⟩ := comm_delta hd ho hΔ hi hs (rfl : t^2=t^2)
  have hu' : u^2 ∈ base Δ := by
    change u^2 • Δ=Δ
    rw [sq,mul_smul,hdu,smul_neg,hdu,neg_neg]
  have htw : u^2 • w= -w := inertia_delta_square hi hw hdu hui
  have htt : u^2 • t=t := hu.sq.rational ho ho 2 (by simpa using ht)
  have hvw : v • w=w := comm_fix_root (L:=base Δ) (x:=w)
    (by rw [hw]) hv
  refine ⟨v*u^2,(dyadicKernel _).mul_mem (comm_le_kernel hv)
    (inertia_mem_kernel hu' hd ho hu.sq),by rw [mul_smul,htt,hvt],
    by rw [mul_smul,htw,smul_neg,hvw],?_⟩
  intro q x hx
  have hvx : v • x=x := comm_fix_root (L:=base Δ) (x:=x)
    (by rw [hx];exact fun a _ => i_nat a q) hv
  rw [mul_smul,sq,mul_smul]
  rcases root_sign hx u with h|h
  · rw [h,h,hvx]
  rw [h,smul_neg,h,neg_neg,hvx]

theorem simultaneous (hd : d.Prime) (ho : ¬d∣2) (hΔ : Δ^2= -(d:ZI))
    (hw : w^2=Δ) (ht : t^4=2) (S : Finset ℕ) (hS : ∀ q ∈ S, Tested d q) :
    ∃ g : GI, Signs Δ w t S g := by
  obtain ⟨g,hg,hgt,hgw,hgq⟩ := negate_many hd hΔ hw ht S hS
  obtain ⟨u,hu,hut,huw,huq⟩ := second_switch hd ho hΔ hw ht
  refine ⟨g*u,(dyadicKernel _).mul_mem hg hu,
    by rw [mul_smul,hut,smul_neg,hgt],
    by rw [mul_smul,huw,smul_neg,hgw],?_⟩
  intro q hq x hx
  rw [mul_smul,huq q x hx,hgq q (hS q hq).1 x hx,ite_eq_left hq]

end ReciprocalSums.Frobenius
