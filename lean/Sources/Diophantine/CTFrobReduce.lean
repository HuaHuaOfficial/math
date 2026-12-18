import DotsCMPlaceTwo
import AstraTameLocalRing
import AstraInertiaFlip
import AstraFrobOver
import AstraRestriction

/-!
# From actual local inertia and Frobenius to the same global prime above two

Each algebraic integer has, in the chosen residue field, a lift which
is zero or an odd root of unity. The lift may vary, but the single prime
used in both absolute predicates does not. The construction works on
both conjugated embeddings without changing the local automorphisms.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsCT.LocalTwo.Unram
open G5.AstraFrob AstraSelmer AstraTame NumberField
open DotsCurve.Center.Receiver.CM.AxisPair.PrincipalTest
open scoped Classical
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "v" => (Rat.castHom ℚ_[2])

section Residue
variable {F:Type*} [Field F] [CharP F 2] (ρ:ZI→+*F)

theorem odd_order (a:ZI) (ha:ρ a≠0) : ∃n:ℕ,Odd n ∧ (ρ a)^n=1 := by
  let : Algebra (ZMod 2) F := (ZMod.castHom (dvd_refl 2) F).toAlgebra
  have hi:IsIntegral (ZMod 2) (ρ a) :=
    IsIntegral.map_of_comp_eq (algebraMap ℤ (ZMod 2)) ρ (Subsingleton.elim _ _)
      (Algebra.IsIntegral.isIntegral a)
  let D:=IntermediateField.adjoin (ZMod 2) ({ρ a}:Set F)
  let : FiniteDimensional (ZMod 2) D := IntermediateField.adjoin.finiteDimensional hi
  let : Finite D := Module.finite_of_finite (ZMod 2)
  let : Fintype D := Fintype.ofFinite D
  let z:D:=⟨ρ a,IntermediateField.mem_adjoin_simple_self _ _⟩
  have hz:z≠0:=fun h=>ha (congrArg Subtype.val h)
  have hD:Odd (Fintype.card D-1) := by
    have he : Fintype.card D=2^(Module.finrank (ZMod 2) D) := by
      rw [Module.card_eq_pow_finrank (K:=ZMod 2), ZMod.card]
    have hh:1<Fintype.card D:=Fintype.one_lt_card
    cases e:Module.finrank (ZMod 2) D with
    | zero => rw [e,pow_zero] at he;omega
    | succ d => rw [e,pow_succ] at he;rw [Nat.odd_iff];omega
  refine ⟨_,hD,?_⟩
  have H:=congrArg D.subtype (FiniteField.pow_card_sub_one_eq_one z hz)
  rw [map_pow,map_one] at H
  exact H

theorem lift_odd (a:ZI) (ha:ρ a≠0) :
    ∃(n:ℕ) (z:ZI), Odd n ∧ z^n=1 ∧ ρ z=ρ a := by
  obtain ⟨n,hn,he⟩:=odd_order ρ a ha
  have hpos:0<n:=by obtain ⟨i,hi⟩:=hn;omega
  have : NeZero n:=⟨hpos.ne'⟩
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot AA n
  let z:ZI:=⟨ζ,hζ.isIntegral hpos⟩
  have hz:IsPrimitiveRoot z n:=IsPrimitiveRoot.of_map_of_injective
    (f:=algebraMap ZI AA) hζ RingOfIntegers.coe_injective
  have hb:(n:F)≠0:=by
    rw [Ne,CharP.cast_eq_zero_iff F 2]
    obtain ⟨i,hi⟩:=hn;omega
  obtain ⟨i,_,hi⟩:=(reduce_primitive ρ hb hz).eq_pow_of_pow_eq_one he
  exact ⟨n,z^i,hn,by rw [←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow],
    by rw [map_pow,hi]⟩

theorem lift_law (τ:GI) (k:ℕ) (hk:0<k)
    (hp:∀a:ZI,ρ a=0→ρ (τ • a)=0)
    (ho:∀n:ℕ,Odd n→∀z:ZI,z^n=1→τ • z=z^k) (a:ZI) :
    ρ (τ • a)=(ρ a)^k := by
  by_cases h:ρ a=0
  · rw [hp a h,h,zero_pow hk.ne']
  obtain ⟨n,z,hn,hz,he⟩:=lift_odd ρ a h
  have h₀:=hp (a-z) (by rw [map_sub,he,sub_self])
  rw [smul_sub,map_sub,ho n hn z hz,map_pow,he] at h₀
  exact sub_eq_zero.mp h₀

end Residue

def send (a:GI) (g:G) : GI := a⁻¹*resGal v g*a

theorem same_prime (a:GI) :
    ∃Q:Ideal ZI,Q.IsPrime ∧ CharP (ZI ⧸ Q) 2 ∧
      ∀g:G,∀k:ℕ,0<k→(∀n:ℕ,Odd n→∀ζ:A,ζ^n=1 → g ζ=ζ^k)→
        ∀x:ZI,Ideal.Quotient.mk Q (send a g • x)=(Ideal.Quotient.mk Q x)^k := by
  obtain ⟨i,_,hi⟩:=compatible v
  let e:=i.comp a.toRingEquiv.toRingHom
  have eq (g:G) (x:AA) : e (send a g x)=g (e x) := by
    change i (a (send a g x))=g (i (a x))
    rw [show a (send a g x)=(resGal v g) (a x) by
      rw [send,←AlgEquiv.mul_apply,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,AlgEquiv.mul_apply],hi]
  let j:=e.comp (algebraMap ZI AA)
  have hj (x:ZI) : V2 (j x) ≤ 1 := by
    have H:=integral_two ((algebraMap A C).comp e) x
    change ‖((j x):C)‖≤1 at H
    rw [PadicComplex.norm_extends] at H
    exact H
  let f : ZI→+*B2 := {
    toFun x := ⟨j x,hj x⟩
    map_zero' := Subtype.ext (map_zero j)
    map_one' := Subtype.ext (map_one j)
    map_add' x y := Subtype.ext (map_add j _ _)
    map_mul' x y := Subtype.ext (map_mul j _ _) }
  let ρ:=red2.comp f
  let := red2_char
  refine ⟨RingHom.ker ρ,RingHom.ker_isPrime _,⟨fun n=>?_⟩,?_⟩
  · rw [←map_natCast (Ideal.Quotient.mk _),Ideal.Quotient.eq_zero_iff_mem,
      RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff k2 2]
  intro g k hk h x
  have hj' (z:ZI) : j (send a g • z)=g (j z) := eq g _
  have hp (z:ZI) (hz:ρ z=0) : ρ (send a g • z)=0 := by
    have hh:=red2_fixed_zero g (x:=f z) hz
    have ht:f (send a g • z)=integral2 g (f z):=Subtype.ext (hj' z)
    exact (congrArg red2 ht).trans hh
  have ho (n:ℕ) (hn:Odd n) (z:ZI) (hz:z^n=1) : send a g • z=z^k := by
    have ji : Function.Injective j := e.injective.comp RingOfIntegers.coe_injective
    apply ji
    rw [hj',h n hn (j z) (by rw [←map_pow,hz,map_one]),map_pow]
  rw [←map_pow,←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem,RingHom.mem_ker,
    map_sub,map_pow,lift_law ρ (send a g) k hk hp ho x,sub_self]

theorem local_inertia (a:GI) {g:G}
    (hg:∀n:ℕ,Odd n→∀ζ:A,ζ^n=1 → g ζ=ζ) : AtInertia 2 (send a g) := by
  obtain ⟨Q,hQ,hc,h⟩:=same_prime a
  exact ⟨Q,hQ,hc,fun x=>(h g 1 (by decide) (fun n hn ζ hζ=>
    (hg n hn ζ hζ).trans (pow_one _).symm) x).trans (pow_one _)⟩

theorem local_frob (a:GI) {g:G}
    (hg:∀n:ℕ,Odd n→∀ζ:A,ζ^n=1 → g ζ=ζ^2) : AbsoluteFrob 2 (send a g) := by
  obtain ⟨Q,hQ,hc,h⟩:=same_prime a
  exact ⟨Q,hQ,hc,h g 2 (by decide) hg⟩

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.odd_order
#print axioms DotsCT.LocalTwo.Unram.lift_odd
#print axioms DotsCT.LocalTwo.Unram.lift_law
#print axioms DotsCT.LocalTwo.Unram.same_prime
#print axioms DotsCT.LocalTwo.Unram.local_inertia
#print axioms DotsCT.LocalTwo.Unram.local_frob
end