import ReciprocalSums.LevelStructures.CrossKDDiscount
import ReciprocalSums.PrincipalSeries.Trace

/-! Finite dyadic testing directly on the three-root curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Duo
open ReciprocalSums.Selmer (Γ Ω ι emb_zero)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open Filter
open scoped Classical Topology
open ReciprocalSums.EllipticCurves (layer)
open ReciprocalSums.WeilPairing (push times_nat)
open ReciprocalSums.DescentCohomology.Bank OddBound Finset
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial OmegaAdd Hand Wave Mode Pair neutral neutral_iff)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial (apply_sum_hom coefficient tariff stepper)
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
open ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.LocalTwo.Unram (L inertia cyclo)
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator (Normal)
open ReciprocalSums.EllipticCurves.Center.Receiver

open ReciprocalSums.DescentCohomology.Pass (imageRank)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Axis point Exact resonance)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial (Tag)
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Halo)
section
variable {V:Type} [CommRing V] [Algebra O V] {α β:k} {e:ℕ}
  {I J T:Type} [AddCommGroup I] [AddCommGroup T] [Fintype J] [Fintype I] [Fintype T]
  {a:I→V} {s t:G→T}

namespace Dial
variable (M:Dial J V) (hα:α≠0) (hm:β≠0) (hl:α≠β)

def contracted (a:I→V) (c:V) (z:G→I→Vect α β e) (g:G) : Tangent V α β e:=
  ∑i,(Dial.atom M) (c*a i) (z g i)

omit [AddCommGroup I] in
lemma contracted_value (c:V) (z:G→I→Vect α β e) (g:G) (v:V) :
    ((Dial.contracted M) a c z g v).val=∑i,
      (PadicInt.toZModPow e (M.coeff (v*(c*a i)))).val • (z g i).val:=by
  rw [contracted,apply_sum_hom]
  change (layer (Geom α β) e).subtype _=_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [atom_at,act_cap,map_nsmul]
  rfl

theorem contracted_eval (p:T→+I) (ha:Wave e a) (ha':Wave e (a ∘ p))
    (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (c d:V) (z:G→I→Vect α β e) (E:Board α β t e) (g h:G) :
    (((Dial.pair M) hα hm hl ha' hs ht ho).cup ((Dial.contracted M) a c z) ((Dial.source M) (a ∘ p) d E) g h).toMul=
    ∏q:I×T,pairing hα hm hl e (z g q.1).val
      (G5.CTSk.act (stable α β) g (shifted α β t E.val h (q.2-t g)))^(M.tariff a e c d (q.1,p q.2)):=by
  change ((Dial.chord M) hα hm hl e ((Dial.contracted M) a c z g)
    (spin (a ∘ p) t α β e g ((Dial.source M) (a ∘ p) d E h))).toMul=_
  rw [(Dial.spin_source M) ha',contracted,map_sum ((Dial.chord M) hα hm hl e),apply_sum_hom,toMul_sum,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _=>?_
  rw [map_sum,toMul_sum]
  exact Finset.prod_congr rfl fun j _=>(Dial.field_pair M) hα hm hl ha c d i (p j) _ _ g

theorem contracted_quiet (p:T→+I) (hp:Function.Surjective p)
    (ha:Wave e a) (ha':Wave e (a ∘ p))
    (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (c d:V) (z:G→I→Vect α β e) (D:Board α β s e)
    (hz:∀g j,shifted α β s D.val g j=(z g (p j)).val) (E:Board α β t e) :
    neutral e (((Dial.pair M) hα hm hl ha' hs ht ho).cup ((Dial.contracted M) a c z) ((Dial.source M) (a ∘ p) d E)):=by
  choose ι hι using hp
  let r:G→Equiv.Perm (I×T) := fun g=>Equiv.addRight (-(p (s g),t g))
  let b:I×T→T := fun q=>ι (q.1+p q.2)-q.2
  have hcollect (q:I×T):p (b q)=q.1:=by simp only [b,map_sub,hι,add_sub_cancel_right]
  have hL:Loc r:=by
    intro g
    filter_upwards [hs.near g,ht.near g] with u hu hv
    simp only [r,hu,hv]
  have hstep (g h:G) (q:I×T):r (g*h) q=r h (r g q):=by
    change q+ -(p (s (g*h)),t (g*h))=q+ -(p (s g),t g)+ -(p (s h),t h)
    rw [hs.add,ht.add,map_add,show (p (s g)+p (s h),t g+t h)=(p (s g),t g)+(p (s h),t h)
      from rfl,neg_add,add_assoc]
  have hsum (g:G) (q:I×T):(r g q).1+p (r g q).2=q.1+p q.2:=by
    change q.1+ -p (s g)+p (q.2+ -t g)=q.1+p q.2
    rw [map_add,map_neg,add_add_add_comm,←neg_add,←map_add,ho,map_zero,neg_zero,add_zero]
  have hcost (g:G) (q:I×T):
      M.tariff a e c d ((r g q).1,p (r g q).2)≡M.tariff a e c d (q.1,p q.2) [MOD (2:ℕ)^e]:=by
    rw [tariff,tariff]
    simp only [hsum]
    exact Nat.ModEq.refl _
  have hr (g:G) (q:I×T):(r g q).2=q.2-t g:=by
    simp only [sub_eq_add_neg]; rfl
  have hb (g:G) (q:I×T):b (r g q)=b q-s g:=by
    dsimp only [b]
    rw [hsum,hr]
    have htg:t g= -s g:=eq_neg_of_add_eq_zero_right (ho g)
    rw [htg];abel
  have h₁ (g:G) (q:I×T): G5.CTSk.act (stable α β) g (D.val (b (r g q)))-D.val (b q)=(z g q.1).val:=by
    rw [hb]
    exact (hz g (b q)).trans (by rw [hcollect])
  have h₂ (g:G) (q:I×T): G5.CTSk.act (stable α β) g (E.val (r g q).2)-E.val q.2=shifted α β t E.val g q.2:=by
    simp only [hr,shifted]
  have h:=permuted_cup hα hm hl r hL hstep e
    (fun q=>M.tariff a e c d (q.1,p q.2)) hcost (fun q=>D.val (b q)) (fun q=>E.val q.2)
    (fun g q=>by rw [h₁];exact (z _ _).property) (fun g q=>by rw [h₂];exact E.property g q.2)
  rw [neutral_iff]
  simp_rw [(Dial.contracted_eval M) hα hm hl p ha ha' hs ht ho]
  simp only [h₁,h₂] at h
  simp only [hr] at h
  exact h

end Dial

end
section
variable {α β:k} {e:ℕ} {I T:Type} [AddCommGroup I] [AddCommGroup T]
  {s:G→T}

theorem hand_board (p:T→+I) (hs:Hand s) (z:G→I→Vect α β e)
    (hz:∀g h j,(z (g*h) j).val=(z g j).val+G5.CTSk.act (stable α β) g (z h (j-p (s g))).val)
    (D:I→Geom α β) (hd:∀g,s g=0→∀i,(z g i).val=G5.CTSk.act (stable α β) g (D i)-D i) :
    ∃E:Board α β s e,∀g t,shifted α β s E.val g t=(z g (p t)).val := by
  let W:G→T→Geom α β:=fun g t=>G5.CTSk.act (stable α β) g (D (p (t-s g)))-(z g (p t)).val
  have hkey (g h:G) (t:T) : W (g*h) t =
      G5.CTSk.act (stable α β) g (W h (t-s g))-(z g (p t)).val:=by
    change _ = G5.CTSk.actHom (stable α β) g (W h (t-s g))-(z g (p t)).val
    unfold W
    rw [hz,hs.add,←sub_sub t (s g) (s h),G5.CTSk.act_mul,map_sub (G5.CTSk.actHom (stable α β) g),map_sub p t (s g)]
    change G5.CTSk.actHom (stable α β) g (G5.CTSk.act (stable α β) h (D (p (t-s g-s h)))) -
        ((z g (p t)).val + G5.CTSk.actHom (stable α β) g (z h (p t-p (s g))).val)=_
    abel
  have hk (g:G) (h:s g=0) (t:T) : W g t=D (p t):=by
    dsimp only [W]
    rw [hd g h,h,sub_zero,sub_sub_cancel]
  have hsnd (v w:G) (h:s v=s w) (t:T) : W v t=W w t:=by
    have he:s (w⁻¹*v)=0:=by
      rw [hs.add,h,←hs.add,inv_mul_cancel,hs.origin]
    calc
      W v t = W (w*(w⁻¹*v)) t := by rw [mul_inv_cancel_left]
      _ = W w t := by simp only [hkey w (w⁻¹*v) t,hk _ he];rfl
  obtain ⟨a,ha⟩:=hs.representatives
  let E:T→Geom α β:=fun t=>W (a t) t
  have hr (g:G) (t:T):shifted α β s E g t=(z g (p t)).val:=by
    have h:=hsnd _ _ (ha t g) t
    rw [hkey] at h
    change G5.CTSk.act (stable α β) g (W (a (t-s g)) (t-s g))-W (a t) t=_
    rw [←h,sub_sub_cancel]
  exact ⟨⟨E,fun g t=>by rw [hr]; exact (z g (p t)).property⟩,hr⟩


end
section
variable {I B T : Type} [AddCommGroup I] [AddCommGroup B] [AddCommGroup T]
  {s:G→I} {t:G→T} {φ:G→B} {r:I} {ζ:A} {α β:k}

theorem Halo.reduce {d:G} {p:T→+I} {r':T} (h:Halo s r ζ φ t r' p d)
    (hs:Hand s) (hφ:Hand φ) (Z:G→Geom α β) (D:Geom α β)
    (hz:∀g g',s g=0→s g'=0→Z (g*g')=Z g+G5.CTSk.act (stable α β) g (Z g'))
    (hfix:∀g,s g=0→φ g=0→Z g=G5.CTSk.act (stable α β) g D-D) :
    ∃D':Geom α β,∀g,t g=0→(2:ℕ) • Z g=G5.CTSk.act (stable α β) g D'-D':=by
  let W:G→Geom α β:=fun g=>Z g-(G5.CTSk.act (stable α β) g D-D)
  have hW (g x:G) (hg:s g=0) (hx:s x=0) : W (g*x)=W g+G5.CTSk.actHom (stable α β) g (W x):=by
    dsimp only [W]
    rw [hz g x hg hx,G5.CTSk.act_mul,map_sub,map_sub]
    change Z g + G5.CTSk.act (stable α β) g (Z x) - (G5.CTSk.act (stable α β) g (G5.CTSk.act (stable α β) x D) - D) =
      Z g - (G5.CTSk.act (stable α β) g D - D) + (G5.CTSk.act (stable α β) g (Z x) - (G5.CTSk.act (stable α β) g (G5.CTSk.act (stable α β) x D) - G5.CTSk.act (stable α β) g D))
    abel
  have zero (g:G) (hg:s g=0) (hg':φ g=0) : W g=0:=sub_eq_zero.mpr (hfix g hg hg')
  have eq (g x:G) (hg:s g=0) (hx:s x=0) (he:φ g=φ x) : W g=W x:=by
    have ho:s (x⁻¹*g)=0:=by rw [hs.add,hg.trans hx.symm,←hs.add,inv_mul_cancel,hs.origin]
    have he':φ (x⁻¹*g)=0:=by rw [hφ.add,he,←hφ.add,inv_mul_cancel,hφ.origin]
    have h':=hW x (x⁻¹*g) hx ho
    rwa [mul_inv_cancel_left,zero _ ho he',map_zero,add_zero] at h'
  refine ⟨D+D-W d,fun g hg=>?_⟩
  have hx:s g=0:=by rw [←h.commutes,hg,map_zero]
  have ham:G5.CTSk.actHom (stable α β) g (W d)=W d-(W g+W g):=by
    have hh:=hW g d hx h.anchor
    have hs':s (g*d)=0:=by rw [hs.add,hx,h.anchor,zero_add]
    rcases h.sign g hg with h'|h'
    · rw [eq (g*d) d hs' h.anchor (by rw [hφ.add,h',zero_add]),
        zero g hx h',zero_add] at hh
      rw [zero g hx h',zero_add,sub_zero,hh.symm]
    · rw [zero _ hs' (by rw [hφ.add,h'];exact h.twice)] at hh
      rw [eq g d hx h.anchor h'] at hh ⊢
      have ht:=eq_neg_of_add_eq_zero_right hh.symm
      rw [ht]
      abel
  change (2:ℕ) • Z g=G5.CTSk.actHom (stable α β) g (D+D-W d)-(D+D-W d)
  rw [map_sub,map_add,ham,two_smul]
  dsimp only [W]
  change Z g+Z g = G5.CTSk.act (stable α β) g D+G5.CTSk.act (stable α β) g D-
      ((Z d-(G5.CTSk.act (stable α β) d D-D))-((Z g-(G5.CTSk.act (stable α β) g D-D))+(Z g-(G5.CTSk.act (stable α β) g D-D))))-
      (D+D-(Z d-(G5.CTSk.act (stable α β) d D-D)))
  abel


end

end ReciprocalSums.CrossPrime.Triad.Duo
end
