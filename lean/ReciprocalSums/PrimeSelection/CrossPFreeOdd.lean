import ReciprocalSums.LevelStructures.CrossKBPut
import ReciprocalSums.GaloisActions.CrossGGood
import ReciprocalSums.GaloisActions.CrossGArtin
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ ι emb_zero)
open Artin (act)
open ReciprocalSums.DescentCohomology.OddBound (Law solve_circle joint_circle)
open ReciprocalSums.DescentCohomology.Bank (stop)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Tame Filter ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open OddBound
open scoped Classical Topology
variable {α β:ℚ} {p e c:ℕ} [Fact p.Prime] {U:Subgroup (Γ ℚ_[p])}
local notation "k" => ℚ_[p]
theorem root_exists (ha:α≠0) (hb:β≠0) (hab:α≠β) (z:Geom α β) (e:ℕ) :
    ∃y:Geom α β,(2:ℕ)^e • y=z := by
  induction e with
  | zero=>exact ⟨z,by simp⟩
  | succ e ih=>
    obtain ⟨y,hy⟩:=ih
    obtain ⟨x,hx⟩:=halve (emb_zero ha) (emb_zero hb) ((ι ℚ).injective.ne hab) y
    exact ⟨x,by rw [pow_succ,mul_smul,two_smul,hx,hy]⟩


theorem unramified (sm:RadicalFrame α β)
    (ho:¬p∣2) (hb:¬p∣Geometry.bad α β)
    (ou:IsOpen (U:Set (Γ k))) (a:GI)
    (hc:∀j:ℕ,Nat.card {x:Vect (α:k) (β:k) j // ∀g∈U,act (α:k) (β:k) g x.val=x.val}≤c)
    (z:U→Geom α β) (hz:∀g h,z (g*h)=z g+act α β (atVertex p a g.val) (z h))
    (he:∀g,(2:ℕ)^e • z g=0) (hloc:Loc z)
    (hoff:∀g:U,AtInertia p (atVertex p a g.val)→z g=0) :
    ∃x:Geom (α:k) (β:k),∀g:U, act (α:k) (β:k) g.val x-x=put α β p a (z g) := by
  have ha':=(sm.pos.trans sm.lt).ne'
  have hm:=sm.pos.ne'
  have hl:=sm.lt.ne.symm
  have hcl:IsClosed (U:Set (Γ k)):=U.isClosed_of_isOpen ou
  let _:CompactSpace U:=isCompact_iff_compactSpace.mp hcl.isCompact
  let _:=finite_vectors ha' hm hl (e+c)
  obtain ⟨Q,hq,hp,hs⟩:=chosen_prime (p:=p) a
  let A:U→*GI:=(atVertex p a).toMonoidHom.comp U.subtype
  have hA:Continuous A:=(atVertex p a).continuous.comp continuous_subtype_val
  let I:Set U:={x|InQ Q (A x)}
  have hr:Rings I:=prime_rings (p:=p) A hA Q (fun g=>hs g.val)
  have hi (x:U) (hx:x∈I) : AtInertia p (atVertex p a x.val):=⟨Q,hq,hp,hx⟩
  let R:U→*AddMonoid.End (Vect α β (e+c)):=(vectors α β (e+c)).comp A
  let w:U→Vect α β (e+c):=fun g=>⟨z g,by
    change (2:ℕ)^(e+c) • z g=0
    rw [pow_add,mul_comm,mul_smul,he,smul_zero]⟩
  have hw:Law R w:=fun g h=>Subtype.ext (hz g h)
  have hn:Loc w:=fun g=>(hloc g).mono fun _ h=>Subtype.ext h
  have ht (x:Vect α β (e+c)):Loc (fun g=>R g x):=fun g=>
    (hA.tendsto g).eventually (vectors_near x (A g))
  have ha (g:U) (hg:g∈I):w g=0:=Subtype.ext (hoff g (hi g hg))
  have hB (g:U) (hg:g∈I) (x:Vect α β (e+c)):R g x=x:=
    Subtype.ext (Geometry.at_odd sm hb (hi g hg) x.val (a:=e+c) x.property)
  obtain ⟨f,hf⟩:=joint_circle hr hw hn ht ha hB
  have hfix:Nat.card {x:Vect α β (e+c) // ∀g:U,R g x=x}≤c:=by
    refine le_trans (Nat.card_le_card_of_injective
      (fun x:{x:Vect α β (e+c) // ∀g:U,R g x=x}=>
        (⟨x.val,fun g=>congrArg Subtype.val (x.property g)⟩:
          {x:Vect α β (e+c) // ∀g:U,act α β (atVertex p a g.val) x.val=x.val})) ?_)
          (put_count ha' hm hl a (hc (e+c)))
    exact fun _ _ h=>Subtype.ext (congrArg
      (fun x:{x:Vect α β (e+c) // ∀g:U,act α β (atVertex p a g.val) x.val=x.val}=>x.val) h)
  obtain ⟨y,hy⟩:=root_exists ha' hm hl (z f) c
  let Y:Vect α β (e+c):=⟨y,by
    change (2:ℕ)^(e+c) • y=0
    rw [pow_add,mul_smul,hy,he]⟩
  obtain ⟨x,hx⟩:=solve_circle hw (stop (e:=e+c)) hfix f hf Y (Subtype.ext hy)
  refine ⟨put α β p a x.val,fun g=>?_⟩
  have heq:act α β (atVertex p a g.val) x.val-x.val=z g:=congrArg Subtype.val (hx g)
  unfold act at heq ⊢
  rw [←heq,map_sub,put_act a g.val x.val]

end ReciprocalSums.CrossPrime.Triad.Bank
end
