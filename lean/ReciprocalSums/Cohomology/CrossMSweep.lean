import ReciprocalSums.Cohomology.CrossMResidue
import ReciprocalSums.PrimeSelection.CrossPAbroad
import ReciprocalSums.ModularForms.CrossHCharge
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {I:Type} {u:Ultrafilter I}
    {a:I→ℕ} {t:I→ℕ} {R:Type} [CommRing R] [Algebra O R] {J:Type} [Fintype J]

open scoped ReciprocalSums.DescentCohomology.Bank in
theorem equal_basis {m₀ m₁:ℚ} (U:Axes (Geom m₀ m₁))
    (B:Module.Basis J O R) (ha:Tendsto t (u:Filter I) atTop)
    (X Y:I→R→+Geom m₀ m₁)
    (hx:∀i x,(2:ℕ)^(t i+1) • X i x=0)
    (hy:∀i x,(2:ℕ)^(t i+1) • Y i x=0)
    (h:∀x,slot U 1 (residue U u (fun i=>t i+1) (fun i=>X i x))=
      slot U 1 (residue U u (fun i=>t i+1) (fun i=>Y i x))):
    ∀ᶠ i in (u:Filter I),(2:ℕ)^(t i) • X i=(2:ℕ)^(t i) • Y i:=by
  have hh:Tendsto (fun i=>t i+1) (u:Filter I) atTop:=
    tendsto_atTop_mono (fun i=>Nat.le_succ (t i)) ha
  have ht:∀ᶠ i in (u:Filter I),∀j:J,
      (2:ℕ)^(t i) • X i (B j)=(2:ℕ)^(t i) • Y i (B j):=by
    refine eventually_all.mpr fun j=>?_
    have hx':BoundedAt u (fun i=>t i+1) (fun i=>X i (B j)):=Eventually.of_forall fun i=>hx i _
    have hy':BoundedAt u (fun i=>t i+1) (fun i=>Y i (B j)):=Eventually.of_forall fun i=>hy i _
    filter_upwards [residue_event U hh hx' 1,residue_event U hh hy' 1] with i h₁ h₂
    simpa only [Nat.add_sub_cancel] using h₁.symm.trans ((h _).trans h₂)
  filter_upwards [ht] with i hi
  have hs (f:R→+Geom m₀ m₁) (hf:∀x,(2:ℕ)^(t i+1) • f x=0):
      ∀x,(2:ℕ)^1 • (((2:ℕ)^(t i) • f) x)=0:=by
    intro x
    rw [AddMonoidHom.nsmul_apply,←mul_smul,←pow_add,add_comm 1,hf]
  refine fee_linear_inj _ _ (hs _ (hx i)) (hs _ (hy i)) ?_
  apply B.ext
  intro j
  apply Subtype.ext
  change ((2:ℕ)^(t i) • X i) (B j)=((2:ℕ)^(t i) • Y i) (B j)
  rw [AddMonoidHom.nsmul_apply,AddMonoidHom.nsmul_apply,hi]

variable {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (m₀ m₁:ℚ)

def exportRow (f:Γ (cutField χ)→R→+Geom (m₀:cutField χ) (m₁:cutField χ)) (x:cutGroup χ):R→+Geom m₀ m₁:=
  (abroad i m₀ m₁).comp (f (A.pull x.val))

omit [Algebra O R] in
theorem export_at (f:Γ (cutField χ)→R→+Geom (m₀:cutField χ) (m₁:cutField χ))
    (x:cutGroup χ) (v:R):
    exportRow A i m₀ m₁ f x v=abroad i m₀ m₁ (f (A.pull x.val) v):=rfl

theorem export_detects {f g:Γ (cutField χ)→R→+Geom (m₀:cutField χ) (m₁:cutField χ)} {c:ℕ}
    (h:∀x:cutGroup χ,c • exportRow A i m₀ m₁ f x=c • exportRow A i m₀ m₁ g x):
    c • f=c • g:=by
  funext y
  apply AddMonoidHom.ext
  intro z
  let x:cutGroup χ:=⟨(ρ y).val,by rw [←cut_fixing];exact (ρ y).property⟩
  have hr:=congrArg (ReciprocalSums.CrossPrime.Triad.Bank.here i m₀ m₁) (DFunLike.congr_fun (h x) z)
  rw [AddMonoidHom.nsmul_apply,AddMonoidHom.nsmul_apply,export_at,export_at,map_nsmul,
    map_nsmul,here_abroad,here_abroad,show A.pull x.val=y from A.back y] at hr
  rw [Pi.smul_apply,Pi.smul_apply,AddMonoidHom.nsmul_apply,AddMonoidHom.nsmul_apply]
  exact hr

theorem announced (U:Axes (Geom m₀ m₁)) (B:Module.Basis J O R)
    (ha:Tendsto t (u:Filter I) atTop)
    (X Y:I→Γ (cutField χ)→R→+Geom (m₀:cutField χ) (m₁:cutField χ))
    (hx:∀j g x,(2:ℕ)^(t j+1) • X j g x=0)
    (hy:∀j g x,(2:ℕ)^(t j+1) • Y j g x=0)
    (hd:∀ᶠ j in (u:Filter I),(2:ℕ)^(t j) • X j≠(2:ℕ)^(t j) • Y j):
    ∃(x:I→cutGroup χ) (z:R),
      slot U 1 (residue U u (fun j=>t j+1) (fun j=>exportRow A i m₀ m₁ (X j) (x j) z))≠
      slot U 1 (residue U u (fun j=>t j+1) (fun j=>exportRow A i m₀ m₁ (Y j) (x j) z)):=by
  have hp (j:I):∃x:cutGroup χ,(2:ℕ)^(t j) • X j≠(2:ℕ)^(t j) • Y j→
      (2:ℕ)^(t j) • exportRow A i m₀ m₁ (X j) x≠(2:ℕ)^(t j) • exportRow A i m₀ m₁ (Y j) x:=by
    by_cases h:(2:ℕ)^(t j) • X j=(2:ℕ)^(t j) • Y j
    · exact ⟨1,fun hn=>False.elim (hn h)⟩
    by_contra hh
    apply h
    apply export_detects A i m₀ m₁
    intro x
    by_contra hx'
    exact hh ⟨x,fun _=>hx'⟩
  choose x h using hp
  by_contra! hn
  have he:=equal_basis U B ha (fun j=>exportRow A i m₀ m₁ (X j) (x j))
    (fun j=>exportRow A i m₀ m₁ (Y j) (x j))
    (fun j z=>by rw [export_at,←map_nsmul,hx,map_zero])
    (fun j z=>by rw [export_at,←map_nsmul,hy,map_zero]) (hn x)
  obtain ⟨j,hj,hj'⟩:=(he.and hd).exists
  exact h j hj' hj


end ReciprocalSums.CrossPrime.Triad.Shore
end
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {I J:Type} [Fintype J] {u:Ultrafilter I} {m₀ m₁:ℚ}
    {n e:ℕ} {p:Polynomial (ReciprocalSums.DescentCohomology.Movement.Store n)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (U:Axes (Geom m₀ m₁))
    {F:cutField χ→+*ℚ_[2]} {s v:Γ (cutField χ)→ℕ}
    {T:Set (Γ (cutField χ))} {X:Tape (m₀:cutField χ) (m₁:cutField χ) p}

lemma export_tors (h:Strict (m₀:cutField χ) (m₁:cutField χ) s v T F p e X)
    (x:cutGroup χ) (z:AdjoinRoot p):
    (2:ℕ)^e • exportRow A i m₀ m₁ X x z=0:=by
  rw [export_at,←map_nsmul,h.capped,map_zero]

lemma export_cross (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (h:Strict (m₀:cutField χ) (m₁:cutField χ) s v T F p e X)
    (x y:cutGroup χ) (z:AdjoinRoot p):
    exportRow A i m₀ m₁ X (x*y) z=exportRow A i m₀ m₁ X x z+
      move m₀ m₁ x (exportRow A i m₀ m₁ X y (ReciprocalSums.DescentCohomology.Radial.phase p s v (A.pull x.val)*z)):=by
  rw [export_at,Subgroup.coe_mul,A.mul _ x.property _ y.property,h.rule,map_add,
    abroad_act he,A.on_cut _ x.property]
  rfl

abbrev World (χ:Quad ℚ) (I R:Type):=(I→cutGroup χ) × R

section Integral
variable {R:Type} [CommRing R] [Algebra O R]
    (u₀:Ultrafilter I) (lam0:(I→cutGroup χ)→R)
    (N:Set (I→cutGroup χ))

def envelope (U:Axes (Geom m₀ m₁)) (u₀:Ultrafilter I)
    (lam0:(I→cutGroup χ)→R) (N:Set (I→cutGroup χ)):
    Submodule O (World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O) where
  carrier:={f|(∀(x:I→cutGroup χ) (z w:R),f (x,z+w)=f (x,z)+f (x,w)) ∧
      (∀(x y:I→cutGroup χ) (z:R),f (x*y,z)=f (x,z)+
        TateImage.limit u₀ (overCut U χ) x *ᵥ f (y,lam0 x*z)) ∧
      ∀x∈N,∀z:R,f (x,z)=0}
  zero_mem':=by
    refine ⟨fun _ _ _=>?_,fun _ _ _=>?_,fun _ _ _=>rfl⟩
    · simp only [Pi.zero_apply,add_zero]
    · simp only [Pi.zero_apply,Matrix.mulVec_zero,add_zero]
  add_mem':=by
    rintro f g ⟨h₁,h₂,h₃⟩ ⟨k₁,k₂,k₃⟩
    refine ⟨fun x z w=>?_,fun x y z=>?_,fun x h z=>?_⟩
    · simp only [Pi.add_apply,h₁,k₁];abel
    · simp only [Pi.add_apply,h₂,k₂,Matrix.mulVec_add];abel
    · simp only [Pi.add_apply,h₃ x h,k₃ x h,add_zero]
  smul_mem':=by
    rintro c f ⟨h₁,h₂,h₃⟩
    refine ⟨fun x z w=>?_,fun x y z=>?_,fun x h z=>?_⟩
    · simp only [Pi.smul_apply,h₁,smul_add]
    · simp only [Pi.smul_apply,h₂,smul_add,Matrix.mulVec_smul]
    · simp only [Pi.smul_apply,h₃ x h,smul_zero]

end Integral

variable {t:I→ℕ} {S W:I→Γ (cutField χ)→ℕ} {N:I→Set (Γ (cutField χ))}
    {Z:I→Tape (m₀:cutField χ) (m₁:cutField χ) p}

def symbol (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (B:Module.Basis J O (AdjoinRoot p))
    (u:Ultrafilter I) (S W:I→Γ (cutField χ)→ℕ)
    (x:I→cutGroup χ):AdjoinRoot p:=
  Shore.anchor B u (fun j=>ReciprocalSums.DescentCohomology.Radial.phase p (S j) (W j) (A.pull (x j).val))

def reading (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (U:Axes (Geom m₀ m₁))
    (u:Ultrafilter I) (t:I→ℕ) (Z:I→Tape (m₀:cutField χ) (m₁:cutField χ) p) (w:World χ I (AdjoinRoot p)):ReciprocalSums.EllipticCurves.Evaluation.V O:=
  residue U u t (fun j=>exportRow A i m₀ m₁ (Z j) (w.1 j) w.2)

def strictSet (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (u:Ultrafilter I) (F:cutField χ→+*ℚ_[2]):Set (I→cutGroup χ):=
  {x|∀ᶠj in (u:Filter I),∃g:Γ ℚ_[2],A.pull (x j).val=resGal F g}

theorem belongs (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (B:Module.Basis J O (AdjoinRoot p))
    (ha:Tendsto t (u:Filter I) atTop)
    (hZ:∀ᶠj in (u:Filter I),Strict (m₀:cutField χ) (m₁:cutField χ) (S j) (W j) (N j) F p (t j) (Z j)):
    reading A i U u t Z∈envelope U u (symbol A B u S W) (strictSet A u F):=by
  have hT (x:I→cutGroup χ):
      ∀ᶠj in (u:Filter I),∀z,(2:ℕ)^(t j) • exportRow A i m₀ m₁ (Z j) (x j) z=0:=
    hZ.mono fun j hj=>export_tors A i hj (x j)
  have hB (x:I→cutGroup χ) (z:I→AdjoinRoot p):
      BoundedAt u t (fun j=>exportRow A i m₀ m₁ (Z j) (x j) (z j)):=
    (hT x).mono fun j hj=>hj (z j)
  refine ⟨fun x z w=>?_,fun x y z=>?_,fun x hx z=>?_⟩
  · simp only [reading,map_add]
    exact residue_add U ha (hB x (fun _=>z)) (hB x (fun _=>w))
  · let a:I→AdjoinRoot p:=fun j=>ReciprocalSums.DescentCohomology.Radial.phase p (S j) (W j) (A.pull (x j).val)
    have h₀:Near u (fun _=>z) z:=fun _=>Eventually.of_forall fun _=>by rw [sub_self];exact dvd_zero _
    have h₁:Near u (fun j=>a j*z) (symbol A B u S W x*z):=(near_anchor B u a).mul h₀
    have hact:BoundedAt u t (fun j=>move m₀ m₁ (x j) (exportRow A i m₀ m₁ (Z j) (y j) (a j*z))):=by
      filter_upwards [hT y] with j hj
      rw [←map_nsmul,hj,map_zero]
    have hsum:BoundedAt u t (fun j=>exportRow A i m₀ m₁ (Z j) (x j) z+
        move m₀ m₁ (x j) (exportRow A i m₀ m₁ (Z j) (y j) (a j*z))):=by
      filter_upwards [hT x,hact] with j hj hj'
      rw [smul_add,hj,hj',add_zero]
    unfold reading
    rw [←h₁.unchanged U ha (fun j=>exportRow A i m₀ m₁ (Z j) (y j)) (hT y),←residue_action U ha (hB y (fun j=>a j*z)) x,
      ←residue_add U ha (hB x (fun _=>z)) hact]
    apply (residue_iff U ha (hB (x*y) (fun _=>z)) hsum).mpr
    intro b
    filter_upwards [hZ] with j hj
    exact congrArg ((2:ℕ)^(t j-b) • ·) (export_cross A i he hj (x j) (y j) z)
  · apply residue_zero U ha
    filter_upwards [hZ,show ∀ᶠj in (u:Filter I),∃g:Γ ℚ_[2],A.pull (x j).val=resGal F g from hx]
      with j hj hx'
    obtain ⟨g,hg⟩:=hx'
    change exportRow A i m₀ m₁ (Z j) (x j) z=0
    rw [export_at,hg,hj.strict,AddMonoidHom.zero_apply,map_zero]

theorem froth {d:ℕ} (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (B:Module.Basis J O (AdjoinRoot p))
    (ha:Tendsto t (u:Filter I) atTop)
    (Y:Fin (2^d+1)→I→Tape (m₀:cutField χ) (m₁:cutField χ) p)
    (ht:∀l j g z,(2:ℕ)^(t j+1) • Y l j g z=0)
    (hY:∀ᶠj in (u:Filter I),∀l,Strict (m₀:cutField χ) (m₁:cutField χ) (S j) (W j)
      (N j) F p (t j+1) (Y l j))
    (hi:∀ᶠj in (u:Filter I),Function.Injective (fun l=>(2:ℕ)^(t j) • Y l j)):
    ∃(r:ℕ) (D:Fin r→World χ I (AdjoinRoot p)→ReciprocalSums.EllipticCurves.Evaluation.V O), d<r ∧
      (∀l,D l∈envelope U u (symbol A B u S W) (strictSet A u F)) ∧
      (∀l,D l∈Submodule.span O (Set.range (fun j=>reading A i U u (fun w=>t w+1) (Y j)))) ∧
      LinearIndependent ℚ_[2] (fun l=>rational (D l)):=by
  let f:=fun j=>reading A i U u (fun w=>t w+1) (Y j)
  have hp (l j:Fin (2^d+1)) (h:l≠j):∃w,slot U 1 (f l w)≠slot U 1 (f j w):=by
    obtain ⟨x,z,hz⟩:=announced A i m₀ m₁ U B ha (Y l) (Y j) (ht l) (ht j)
      (hi.mono fun w hw h' =>h (hw h'))
    exact ⟨(x,z),hz⟩
  obtain ⟨r,D,hr,hd,hfree⟩:=independent_readings U f hp
  refine ⟨r,D,hr,fun l=>?_,hd,hfree⟩
  have hh:Submodule.span O (Set.range f)≤envelope U u (symbol A B u S W) (strictSet A u F):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact belongs A i U he B (tendsto_atTop_mono (fun w=>Nat.le_succ (t w)) ha)
      (hY.mono fun w hw=>hw j)
  exact hh (hd l)


end ReciprocalSums.CrossPrime.Triad.Shore
end


set_option autoImplicit false
