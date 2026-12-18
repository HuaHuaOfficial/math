import DotsCrossMFall
import DotsLoomFixed

/-! All arithmetic identities used in a finite list of previous
Frobenius conditions hold **at the same moving primes** at any preselected
precision, including identities between combinations of distinct rows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace DotsLift.CrossPrime.Triad.Shore
open DotsCurve DotsCurve.Center DotsCurve.Evaluation DotsCurve.TateImage
open DotsCurve.Derivative DotsCurve.Inert DotsCurve.Horizontal
open DotsCurve.Derivative.Distribution.Fixed (representative repr_val)
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraTate G5.AstraShear Filter Matrix
open DotsCurve.Tower.Binary.Port DotsCT.Radial DotsCT.Pass G5.AstraFrob AstraRay
open DotsCT.Movement DotsCurve.Tower AstraResidual
open DotsCT.Braid (vanish_difference)
open DotsCurve.Tower.Binary.Duo DotsCT.LocalTwo DotsWeil
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {I J R:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {α β:ℚ} {U:Axes (DotsLift.CrossPrime.Triad.Geom α β)}
    {a:I→ℕ} {lam0:(I→cutGroup χ)→R} {L:I→cutGroup χ→R}
    {g:I→cutGroup χ→R→+DotsLift.CrossPrime.Triad.Geom α β}
variable {e:ℕ} {f:World χ I R→DotsCurve.Evaluation.V O}

/-- An actual row of capped cochains approximates this integral row.
Every input in the product of cut groups is allowed to vary. -/
def Proxy (U:Axes (DotsLift.CrossPrime.Triad.Geom α β)) (u:Ultrafilter I) (e:ℕ)
    (f:World χ I R→DotsCurve.Evaluation.V O) (g:I→cutGroup χ→R→+DotsLift.CrossPrime.Triad.Geom α β) : Prop :=
  ∀x:I→cutGroup χ,∀v:R,∀ᶠ i in (u:Filter I),slot U e (f (x,v))=g i (x i) v

theorem Tracks.proxy (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (e:ℕ) :
    Proxy U u e (register U u a g) (fun i=>(2:ℕ)^(a i-e) • g i) := by
  intro x v
  exact residue_event U ha (tr.capped.mono fun i hi=>hi (x i) v) e

theorem Proxy.add {f':World χ I R→DotsCurve.Evaluation.V O} {g':I→cutGroup χ→R→+DotsLift.CrossPrime.Triad.Geom α β}
    (hf:Proxy U u e f g) (hf':Proxy U u e f' g') :
    Proxy U u e (f+f') (g+g') := by
  intro x v
  filter_upwards [hf x v,hf' x v] with i hi hi'
  simp only [Pi.add_apply,AddMonoidHom.add_apply,map_add,hi,hi']

theorem Proxy.smul (hf:Proxy U u e f g) (c:O):
    Proxy U u e (c • f) ((PadicInt.toZModPow e c).val • g) := by
  intro x v
  filter_upwards [hf x v] with i hi
  change slot U e (c • f (x,v))=(PadicInt.toZModPow e c).val • g i (x i) v
  rw [←hi]
  exact slot_approx U e (AddMonoidHom.id (DotsCurve.Evaluation.V O)) c (f (x,v))

theorem Proxy.columns (hf:Proxy U u e f g)
    (hlin:∀x:I→cutGroup χ,∀v w,f (x,v+w)=f (x,v)+f (x,w))
    (hc:∀ᶠ i in (u:Filter I),∀x v,(2:ℕ)^e • g i x v=0)
    (B:Module.Basis J O R) (x:I→cutGroup χ):
    ∀ᶠ i in (u:Filter I),∀v:R,slot U e (f (x,v))=g i (x i) v := by
  let w:R→+DotsCurve.Evaluation.V O:=AddMonoidHom.mk' (fun v=>f (x,v)) (hlin x)
  filter_upwards [hc,eventually_all.mpr (fun j:J=>hf x (B j))] with i hi hi'
  exact by_columns B ((slot U e).comp w) (g i (x i)) e
    (fun v=>slot_tors U e _) (hi (x i)) hi'

theorem Proxy.old (hf:Proxy U u e f g)
    (hc:∀ᶠ i in (u:Filter I),∀x v,(2:ℕ)^e • g i x v=0)
    (B:Module.Basis J O R) (S:Finset (I→cutGroup χ))
    (hx:∀x∈S,∀v,f (x,v)=0):
    ∀ᶠ i in (u:Filter I),∀x∈S,∀v:R,g i (x i) v=0 := by
  have h0 (x:I→cutGroup χ) (h:x∈S) : ∀ᶠ i in (u:Filter I),∀v:R,g i (x i) v=0:=by
    filter_upwards [hc,eventually_all.mpr (fun j:J=>hf x (B j))] with i hi hi'
    apply by_columns B (g i (x i)) 0 e (hi (x i)) (fun _=>by simp)
    intro j
    rw [←hi',hx x h,map_zero,AddMonoidHom.zero_apply]
  filter_upwards [eventually_all.mpr (fun j:S=>h0 j.val j.property)] with i hi
  exact fun x h=>hi ⟨x,h⟩

#print axioms Tracks.proxy
#print axioms Proxy.add
#print axioms Proxy.smul
#print axioms Proxy.columns
#print axioms Proxy.old
end DotsLift.CrossPrime.Triad.Shore
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000


namespace DotsLift.CrossPrime.Triad.Shore
open DotsCurve DotsCurve.Center DotsCurve.Evaluation DotsCurve.TateImage
open DotsCurve.Derivative DotsCurve.Inert DotsCurve.Horizontal
open DotsCurve.Derivative.Distribution.Fixed (representative repr_val)
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraTate G5.AstraShear Filter Matrix
open DotsCurve.Tower.Binary.Port DotsCT.Radial DotsCT.Pass G5.AstraFrob AstraRay
open DotsCT.Movement DotsCurve.Tower AstraResidual
open DotsCT.Braid (vanish_difference)
open DotsCurve.Tower.Binary.Duo DotsCT.LocalTwo DotsWeil
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {I J R:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {α β:ℚ} {U:Axes (DotsLift.CrossPrime.Triad.Geom α β)}
    {a:I→ℕ} {lam0:(I→cutGroup χ)→R} {L:I→cutGroup χ→R}
    {g:I→cutGroup χ→R→+DotsLift.CrossPrime.Triad.Geom α β}
variable {e:ℕ} {f:World χ I R→DotsCurve.Evaluation.V O}


variable {W:Type} [CommRing W]
/-- The correction that enforces vanishing on the negative square is
visible on the true moving torsion row, uniformly at any fixed depth. -/
theorem Tracks.proxy_orient (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀x:I→cutGroup χ,Near u (fun i=>L i (x i)) (lam0 x))
    (h:I→cutGroup χ) (hh:lam0 h = -1) (e:ℕ) :
    let δ:O:=(TateImage.limit u (DotsLift.CrossPrime.Triad.overCut U χ) h + 1).det
    let w:R→+DotsCurve.Evaluation.V O:=rebate U u h _ (tr.inside ha hl) 1
    Proxy U u e (orientAt U u h (register U u a g))
      (fun i=>fixedRow e (a i) δ ((slot U e).comp w) (L i) (g i)) := by
  intro δ w x t
  have hi:=tr.inside (U:=U) ha hl
  let F:R→+DotsCurve.Evaluation.V O:=AddMonoidHom.mk' (fun v=>register U u a g (x,v)) (hi.1 x)
  have hcorr:orientAt U u h (register U u a g) (x,t)=
      register U u a g (x,δ • t) -
      (TateImage.limit u (DotsLift.CrossPrime.Triad.overCut U χ) x *ᵥ w (lam0 x*t) - w t):=by
    have hscale : register U u a g (x,δ • t) = δ • register U u a g (x,t) :=
      scalars U F δ t
    rw [hscale,orientAt_value hi h hh]
    change δ • _ + _ = δ • _ -
        (_ *ᵥ (-offset U u h _ (1*(lam0 x*t))) - (-offset U u h _ (1*t)))
    rw [one_mul,one_mul,Matrix.mulVec_neg]
    abel
  filter_upwards [tr.proxy (U:=U) ha e x (δ • t),
    slot_motion (u:=u) U e x (w (lam0 x*t)),hl x e] with i h₀ h₁ h₂
  have h₃ : slot U e (w (L i (x i)*t)) = slot U e (w (lam0 x*t)) :=
    vanish_difference ((slot U e).comp w) (fun _=>slot_tors U e _)
      (by rw [← sub_mul]; exact dvd_mul_of_dvd_left h₂ t)
  simp only [hcorr,map_sub,h₀,h₁,fixedRow_value,AddMonoidHom.comp_apply,h₃,
    Pi.smul_apply,AddMonoidHom.smul_apply]

#print axioms Tracks.proxy_orient

variable {P:R→+*W}

def Meets (U:Axes (DotsLift.CrossPrime.Triad.Geom α β)) (u:Ultrafilter I)
    (P:R→+*W) (e:ℕ) (A:I→AddSubmonoid (cutGroup χ→W→+DotsLift.CrossPrime.Triad.Geom α β)) :
    Submodule O (World χ I R→DotsCurve.Evaluation.V O) where
  carrier:={f| ∃y:I→cutGroup χ→W→+DotsLift.CrossPrime.Triad.Geom α β,
    Proxy U u e f (fun i x=>(y i x).comp P.toAddMonoidHom) ∧
    ∀ᶠ i in (u:Filter I),y i∈A i}
  zero_mem' := by
    refine ⟨0,?_,Eventually.of_forall fun i=>(A i).zero_mem⟩
    intro x v
    exact Eventually.of_forall fun i=>by simp
  add_mem' := by
    rintro f f' ⟨y,hy,hy'⟩ ⟨z,hz,hz'⟩
    refine ⟨y+z,?_,(hy'.and hz').mono fun i hi=>(A i).add_mem hi.1 hi.2⟩
    exact hy.add hz
  smul_mem' := by
    rintro c f ⟨y,hy,hy'⟩
    refine ⟨(PadicInt.toZModPow e c).val • y,?_,hy'.mono fun i hi=>(A i).nsmul_mem hi _⟩
    exact hy.smul c

theorem Meets.read {A:I→AddSubmonoid (cutGroup χ→W→+DotsLift.CrossPrime.Triad.Geom α β)}
    (h:f∈Meets U u P e A)
    (hcap:∀ᶠ i in (u:Filter I),∀y∈A i,∀x v,(2:ℕ)^e • y x v=0)
    (B:Module.Basis J O R)
    (hlin:∀x:I→cutGroup χ,∀v w,f (x,v+w)=f (x,v)+f (x,w))
    (D:Finset (I→cutGroup χ)):
    ∀ᶠ i in (u:Filter I),∃y∈A i,∀x∈D,∀v:R,slot U e (f (x,v))=y (x i) (P v) := by
  obtain ⟨y,hy,hy'⟩:=h
  have hc:∀ᶠ i in (u:Filter I),∀x v,(2:ℕ)^e • y i x (P v)=0 :=
    (hcap.and hy').mono fun i hi x v=>hi.1 _ hi.2 _ _
  filter_upwards [hy',eventually_all.mpr (fun j:D=>hy.columns hlin hc B j.val)] with i hi hj
  exact ⟨y i,hi,fun x hx=>hj ⟨x,hx⟩⟩

theorem Meets.old {A:I→AddSubmonoid (cutGroup χ→W→+DotsLift.CrossPrime.Triad.Geom α β)}
    (h:f∈Meets U u P e A)
    (hcap:∀ᶠ i in (u:Filter I),∀y∈A i,∀x v,(2:ℕ)^e • y x v=0)
    (B:Module.Basis J O R) (hs:Function.Surjective P)
    (hlin:∀x:I→cutGroup χ,∀v w,f (x,v+w)=f (x,v)+f (x,w))
    (D:Finset (I→cutGroup χ)) (hd:∀x∈D,∀v,f (x,v)=0)
    (x:I→cutGroup χ):
    ∀ᶠ i in (u:Filter I),∃y∈A i,(∀t∈D,∀v:W,y (t i) v=0) ∧
      ∀v:R,slot U e (f (x,v))=y (x i) (P v) := by
  filter_upwards [Meets.read h hcap B hlin (insert x D)] with i hi
  obtain ⟨y,hy,he⟩:=hi
  refine ⟨y,hy,?_,he x (Finset.mem_insert_self _ _)⟩
  intro t ht v
  obtain ⟨z,rfl⟩:=hs v
  rw [←he t (Finset.mem_insert_of_mem ht),hd t ht,map_zero]

#print axioms Meets.read
#print axioms Meets.old
end DotsLift.CrossPrime.Triad.Shore
end
