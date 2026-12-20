import ReciprocalSums.LocalOperators.Mooring
import ReciprocalSums.LocalOperators.Nudge
import ReciprocalSums.Descent.SplitPrimes.Board
import ReciprocalSums.DescentCohomology.CTGood

/-! Pull the very same two finite coordinates down the
chosen local embedding. The clock is extended by zero only away from
the cut group; no homomorphism on the absolute rational group is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Radial ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center Filter
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Carrier
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {n k e r:ℕ} {p:ArithmeticFiber n} {Q:Lens p} {m:ℚ}
    {χ:Quad ℚ} {S:Finset ℕ} {u:Oˣ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k₂} {a₀ b₀:GI}
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {θ₀:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:(cutField χ).fixingSubgroup→*Digit (height r)}
    {ψ₀:cutGroup χ→*Digit (height r)}

def roll (θ₀:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (r:ℕ)
    (ψ₀:cutGroup χ→*Digit (height r)) (u:Oˣ) (n:ℕ) (g:GI):
    Lens.Address n (height r) :=
  (Angle.both (n+1) ((ReciprocalSums.OnePlace.scale u.val).comp θ₀) ψ₀
    (pin (cutGroup χ) g)).toAdd

theorem roll_value (u:Oˣ) (n:ℕ) (g:GI) (hg:g∈cutGroup χ):
    roll θ₀ r ψ₀ u n g=(Angle.both (n+1) ((ReciprocalSums.OnePlace.scale u.val).comp θ₀)
      ψ₀ ⟨g,hg⟩).toAdd:=by
  rw [roll,pin_of _ _ hg]

private theorem pull_motion {J:Type} [AddCommGroup J]
    (f:cutGroup χ→*Multiplicative J) (hc:IsLocallyConstant f)
    (e:ℕ) (he:∀j:J,(2:ℕ)^e • j=0):
    Motion (cutGroup χ) (fun g=>(f (pin (cutGroup χ) g)).toAdd):=by
  have hf:Loc f:=(IsLocallyConstant.iff_eventually_eq _).mp hc
  refine ⟨fun g=>?_,fun g hg v hv=>?_,e,he⟩
  · exact ((hf.pre (near_pin (cutGroup χ) (Center.cut_open χ))) g).mono
      fun v hv=>congrArg Multiplicative.toAdd hv
  rw [pin_of _ _ (Subgroup.mul_mem _ hg hv),pin_of _ _ hg,pin_of _ _ hv]
  exact congrArg Multiplicative.toAdd (map_mul f ⟨g,hg⟩ ⟨v,hv⟩)

set_option maxHeartbeats 250000 in
theorem roll_motion (ht:Continuous θ₀) (hψ:Continuous ψ₀)
    (u:Oˣ) (hh:n+1 ≤ height r):
    Motion (cutGroup χ) (roll θ₀ r ψ₀ u n):=by
  let b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic:=(ReciprocalSums.OnePlace.scale u.val).comp θ₀
  have hc:Continuous b:=(scale_cont u.val).comp ht
  have hd:IsLocallyConstant ψ₀:=fun z=>hψ.isOpen_preimage z (isOpen_discrete _)
  exact pull_motion (χ:=χ) (J:=Lens.Address n (height r)) (Angle.both (n+1) b ψ₀)
    (Angle.both_lc (χ:=χ) (h:=height r) (b:=b) (ρ:=ψ₀) (n+1) hc hd)
    (height r) (exposed hh)

theorem roll_actual (A:Anchor χ ρ)
    (ht':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→θ x=θ₀ y)
    (hψ':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→ψ x=ψ₀ y)
    (u:Oˣ) (hh:n+1 ≤ height r) (Q:Lens p) (k:ℕ) (g:GI) (hg:g∈cutGroup χ):
    Q.unbeam u k (height r) (roll θ₀ r ψ₀ u n g)=
      phase (Q.raised k) (project (qθ ρ θ r)) (project (ψ.comp ρ)) (A.pull g):=by
  let x:=ρ (A.pull g)
  let y:cutGroup χ:=⟨g,hg⟩
  have he:x.val=y.val:=A.on_cut g hg
  rw [roll_value u n g hg]
  change Q.unbeam u k (height r) (PadicInt.toZModPow (n+1)
    (u.val*(θ₀ y).toAdd),(ψ₀ y).toAdd)=_
  rw [←ht' x y he,←hψ' x y he]
  exact Q.unbeam_actual u hh (θ x).toAdd (ψ x).toAdd

theorem return_inside (he:Intertwines i ρ) (ha:Aligned i F a₀) (σ:Γ k₂):
    twistedRes dyad a₀⁻¹ σ∈cutGroup χ:=by
  change a₀⁻¹*resGal (Rat.castHom k₂) σ*(a₀⁻¹)⁻¹∈cutGroup χ
  rw [inv_inv]
  exact ha.inside he σ

theorem roll_local (he:Intertwines i ρ) (ha:Aligned i F a₀)
    (ht':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→θ x=θ₀ y)
    (hψ':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→ψ x=ψ₀ y)
    (u:Oˣ) (n:ℕ):
    roll θ₀ r ψ₀ u n ∘ twistedRes dyad a₀⁻¹=gauge ρ θ r ψ u n F:=by
  funext σ
  let x:=ρ (resGal F σ)
  let y:cutGroup χ:=⟨_,return_inside he ha σ⟩
  have hy:x.val=y.val:=by
    change (ρ (resGal F σ)).val=a₀⁻¹*resGal (Rat.castHom k₂) σ*(a₀⁻¹)⁻¹
    rw [inv_inv,ha.restrict he σ]
  rw [Function.comp_apply,roll_value u n _ (return_inside he ha σ)]
  change (PadicInt.toZModPow (n+1) (u.val*(θ₀ y).toAdd),(ψ₀ y).toAdd)=
    (PadicInt.toZModPow (n+1) (u.val*(θ x).toAdd),(ψ x).toAdd)
  rw [ht' x y hy,hψ' x y hy]

theorem roll_gauge (he:Intertwines i ρ) (ha:Aligned i F a₀) (hb:χ b₀=χ a₀)
    (hs:Splits χ)
    (ht':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→θ x=θ₀ y)
    (hψ':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→ψ x=ψ₀ y)
    (u:Oˣ) (n:ℕ):
    roll θ₀ r ψ₀ u n ∘ twistedRes dyad a₀⁻¹=realGauge hs b₀ θ₀ r ψ₀ u n:=
  (roll_local he ha ht' hψ' u n).trans (equal_gauges he ha hb hs ht' hψ' u n)

theorem Motion.as_hand {I:Type} [AddCommGroup I] {b:Γ ℚ→I} {w:Γ k₂→I}
    (hb:Motion (cutGroup χ) b) (he:Intertwines i ρ) (ha:Aligned i F a₀)
    (hw:b ∘ twistedRes dyad a₀⁻¹=w):Hand w:=by
  subst w
  obtain ⟨t,ht⟩:=hb.stop
  refine ⟨hb.near.pre (twistedRes dyad a₀⁻¹).continuous,?_,t,fun g=>ht _⟩
  intro g f
  exact (congrArg b (map_mul (twistedRes dyad a₀⁻¹) g f)).trans
    (hb.plus _ (return_inside he ha g) _ (return_inside he ha f))

theorem actual_board {I:Type} [AddCommGroup I] {b:Γ ℚ→I} {t:Γ k₂→I}
    {P D:I→Geom m} (he:Intertwines i ρ) (ha:Aligned i F a₀) (hs:χ b₀=χ a₀)
    (hb:Motion (cutGroup χ) b) (hd:∀j,(2:ℕ)^e • D j=P j)
    (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g))
    (ho:∀g,b (twistedRes dyad a₀⁻¹ g)+t g=0):
    (fun j=>branchAt m b₀ (D (-j)))∈Board (m:k₂) t e:=by
  have h:=(oriented_thread hb hs hd hp).at_place dyad a₀⁻¹
  rw [pair_place a₀ b₀ D ho] at h
  exact fun g j=>h.apt g (return_inside he ha g) j

end ReciprocalSums.DescentCohomology.Braid
end

/-! Recover the literal global CM table from the signed
sheet, retaining its chosen clock, its local restriction and its division
points. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]

open ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Braid
variable {N K p q r n:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {z:ClassGroup (𝓞 W)→O}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {b₀:GI} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {sm:Sample K ε m} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)}
    {B:I (n+1)×I (height r)→Geom (m:k₂)}

theorem Fed.actual
    (h:Fed sm hs b₀ r n X J ιc π₀ z D ((ReciprocalSums.OnePlace.scale u.val).comp θ) E ξ Y B)
    (e:ℕ):
    ∃(x:(cutField χ).fixingSubgroup)
      (φ:(cutField χ).fixingSubgroup→*Digit (height r)),
    ExactTame (cutField χ).fixingSubgroup r x ∧ Signed r x φ ∧ E φ ∧
    (∀(g:(cutField χ).fixingSubgroup)(g':cutGroup χ),g.val=g'.val→φ g=ξ g') ∧
    ∃P Z:Lens.Address n (height r)→Geom m,
      (∀j,(2:ℕ)^e • Z j=P j) ∧
      (∀g∈cutGroup χ,∀j,act m g (P j)=P (j+roll θ r ξ u n g)) ∧
      B=branchAt m b₀ ∘ P:=by
  obtain ⟨x,φ,hx,hφ,hE,hf,P,R,L,a,_,T,_,_,hB⟩:=h
  let Y₀:=Angle.groupRow X.o X.πN ιc J R P L a z m (D (n+1))
  let h₂:=ReciprocalSums.Selmer.geometric_half sm.gates.1.ne' sm.gates.2.1.ne
  refine ⟨x,φ,hx,hφ,hE,hf,Y₀,fun j=>Integral.halves h₂ (Y₀ j) e,
    fun j=>Integral.many h₂ (Y₀ j) e,?_,hB⟩
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  have hc:∀σ:cutGroup χ,∀j,act m σ.val (Y₀ j)=Y₀ (j+(Angle.both (n+1) b ξ σ).toAdd):=
    Integral.pile_equivariant (ordinary m) (Angle.both (n+1) b ξ) (Angle.coord₂ L a z)
      (Angle.raised ιc J m 1 X.o X.πN R P (D (n+1))) (fun σ=>slide_high T (D (n+1)) σ 1)
  intro g hg j
  rw [roll_value u n g hg]
  exact hc ⟨g,hg⟩ j

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! Keep the two local clearing costs separate until the
actual Weil cup. The costs may vary by place, but a single total cost
applies to the global cochain. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent Finset Filter
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K} {I:Type} [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {e:ℕ} {X Y:Γ K→I→Geom m} {x y:I→Geom m}

lemma light.times (hx:light e x) (c:ℕ):light e (c • x):=by
  intro j
  rw [Pi.smul_apply,smul_comm,hx,smul_zero]

lemma dot_times (b:Γ K→I) (g:Γ K) (c:ℕ) (x:I→Geom m):
    dot b g (c • x)=c • dot b g x:=by
  funext j
  exact map_nsmul (actHom m g) c (x (j+b g))

lemma Thread.times (hx:Thread H b e X) (c:ℕ):Thread H b e (c • X):=by
  refine ⟨fun g hg=>(hx.bright hg).times c,fun j g=>?_,fun g hg f hf j=>?_⟩
  · exact (hx.near j g).mono fun f he=>congrArg (c • ·) he
  simp only [Pi.smul_apply,hx.law g hg f hf,smul_add]
  exact congrArg (· + c • X g j) (map_nsmul (actHom m g) c (X f (j+b g))).symm

lemma paid.times {R:Set (Γ K)} (h:paid H b e X R) (c:ℕ):
    paid H b e (c • X) R:=by
  obtain ⟨x,hx,hh⟩:=h
  refine ⟨c • x,hx.times c,fun g hg hR=>?_⟩
  rw [Pi.smul_apply,hh g hg hR,slip,slip,dot_times,smul_sub]

lemma paid.of_zero {R:Set (Γ K)} (h:∀g∈H,g∈R→X g=0):paid H b e X R:=by
  refine ⟨0,fun j=>smul_zero _,fun g hg hR=>?_⟩
  rw [h g hg hR]
  funext j
  change 0=actHom m g 0-0
  rw [map_zero,sub_zero]

variable [Fintype I] (hm:m≠0) (hl:m≠1)

theorem balance (hx:light e x) (hy:light e y) (i:ℕ):
    silk hm hl e ((2:ℕ)^i • x) y=silk hm hl e x ((2:ℕ)^i • y):=by
  induction i with
  | zero => rw [pow_zero,one_smul,one_smul]
  | succ i ih =>
    rw [pow_succ',mul_smul,mul_smul,two_smul,two_smul,
      silk_left hm hl (hx.times _) (hx.times _) hy,
      silk_right hm hl hx (hy.times _) (hy.times _),ih]

theorem trade {a c:ℕ}
    (hx:Thread H b e X) (hy:Thread H b e Y)
    (h:Split H (2^e) (braid hm hl b e ((2:ℕ)^a • X) ((2:ℕ)^c • Y))):
    Split H (2^e) (braid hm hl b e ((2:ℕ)^(a+c) • X) Y):=by
  obtain ⟨f,hf,h⟩:=h
  refine ⟨f,hf,fun g hg=>⟨(h _ hg).1,fun w hw=>?_⟩⟩
  refine Eq.trans ?_ ((h _ hg).2 w hw)
  change silk hm hl e ((2:ℕ)^(a+c) • X g) (dot b g (Y w))=
    silk hm hl e ((2:ℕ)^a • X g) (dot b g ((2:ℕ)^c • Y w))
  rw [pow_add,mul_comm,mul_smul,dot_times,
    balance hm hl ((hx.bright hg).times _) ((hy.bright hw).dot b g)]

end ReciprocalSums.DescentCohomology.Braid
end

/-! The local-to-global clearing lemma. No prime,
exceptional or otherwise, is removed from the quantifier. -/
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.DescentCohomology.Tame
open scoped Classical Topology
variable {H:Subgroup (Γ ℚ)} {m:ℚ} {I:Type} [AddCommGroup I] {e a c C:ℕ}
    {b:Γ ℚ→I} {X Y:Γ ℚ→I→Geom m} {p:ℕ} [Fact p.Prime] {z:GI}

lemma restrict_times (v:Site) (z:GI) (l:ℕ) (X:Γ ℚ→I→Geom m):
    restrictAt v z (l • X)=l • restrictAt v z X:=by
  funext g j
  exact map_nsmul (twistedPoint v z m) l (X (twistedRes v z g) j)

theorem cleared.more (h:cleared H b e X Y p z) (l:ℕ):
    cleared H b e (l • X) Y p z:=by
  unfold cleared at *
  simp only [restrict_times] at *
  rcases h with hx|⟨Q,hQ,hP,hs,hx,hy⟩
  · exact Or.inl (hx.times l)
  exact Or.inr ⟨Q,hQ,hP,hs,hx.times l,hy⟩

def Invoice (H:Subgroup (Γ ℚ)) (b:Γ ℚ→I) (e C:ℕ)
    (X Y:Γ ℚ→I→Geom m) (p:ℕ) [Fact p.Prime] (z:GI):Prop:=
  ∃a c:ℕ,a+c≤C ∧ cleared H b e ((2:ℕ)^a • X) ((2:ℕ)^c • Y) p z

theorem Invoice.allocate (h:Invoice H b e C X Y p z):
    ∃a c:ℕ,C=a+c ∧ cleared H b e ((2:ℕ)^a • X) ((2:ℕ)^c • Y) p z:=by
  obtain ⟨i,j,hle,h⟩:=h
  refine ⟨C-(i+j)+i,j,by omega,?_⟩
  rw [pow_add,mul_smul]
  exact h.more _

variable [Fintype I] (hm:m≠0) (hl:m≠1)

theorem invoices {χ:Quad ℚ}
    (hb:Motion (cutGroup χ) b) (hx:Thread (cutGroup χ) b e X)
    (hy:Thread (cutGroup χ) b e Y)
    (h:∀r:ℕ,∀[Fact r.Prime],r≠2→∀z:GI,Invoice (cutGroup χ) b e C X Y r z):
    Compass.OddZero χ (2^e) (braid hm hl b e ((2:ℕ)^C • X) Y):=by
  intro r hr ho z
  obtain ⟨i,j,hij,hc⟩:=(h r ho z).allocate
  have hloc:=cleared.total hm hl hb (hx.times _) (hy.times _)
    (Center.cut_open χ) ho z hc
  rw [braid_at hm hl (vertex r) z (place_ne_zero _ hm) (place_ne_one _ hl),
    restrict_times,restrict_times] at hloc
  change Split (subPlace (cutGroup χ) r z) (2^e)
    (localValue (vertex r) z (braid hm hl b e ((2:ℕ)^C • X) Y))
  rw [braid_at hm hl (vertex r) z (place_ne_zero _ hm) (place_ne_one _ hl),
    restrict_times,hij]
  exact trade _ _ (hx.at_place _ _) (hy.at_place _ _) hloc

end ReciprocalSums.DescentCohomology.Braid
end

/-! Outside the actual bad set and the moving prime,
both cochains vanish on the same inertia.  No assertion that two
inertia subgroups have trivial intersection is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass ReciprocalSums.WeilPairing
open ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary
open ReciprocalSums.OnePlace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open scoped Pointwise Classical Topology ReciprocalSums.EllipticCurves.Center.System
variable {m ε:ℚ} {l n r e:ℕ} {S:Finset ℕ} {χ:Quad ℚ}
    {I:Type} [AddCommGroup I] {b:GI→I} {X Y:GI→I→Geom m}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {F:cutField χ→+*ℚ_[2]} {P:Polynomial (Store n)}
    {s v:Γ (cutField χ)→ℕ} {R:Tape (m:cutField χ) P}
    {p:ℕ} [hp:Fact p.Prime]

def QuietOn (χ:Quad ℚ) (r:ℕ) (S:Finset ℕ) (X:GI→I→Geom m):Prop:=
  ∀g∈cutGroup χ,Off (2*(r:ZI)) g→(∀q∈S,¬AtInertia q g)→X g=0

theorem Thread.calm (h:Thread (cutGroup χ) b e X) (hX:QuietOn χ r S X)
    (hρ:Function.Surjective ρ) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (ho:p≠2) (hn:p∉S) (hr:¬p∣r)
    {x:GI} (hx:x∈cutGroup χ) (hi:AtInertia p x):X x=0:=by
  obtain ⟨Q,hQ,hq,hx'⟩:=hi
  have hp2:¬p∣2:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  have hnr:(2:ZI)*r∉Q:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_mul,map_ofNat,map_natCast]
    exact mul_ne_zero (by simpa using mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p 2).mp hp2)
      (mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p r).mp hr)
  by_cases ha:∀q∈S,¬AtInertia q x
  · exact hX _ hx ⟨Q,hQ,hnr,hx'⟩ ha
  push Not at ha
  obtain ⟨l,hl,hl'⟩:=ha
  obtain ⟨v,s,hv,hs,hw⟩:=turn_prime ho Q hρ
  have eq {g:GI} {q:ℕ} (aq:q∈S) (ag:AtInertia q g) : g • v=v :=
    prime_away (p:=p) (hS q aq).1 (fun hq=>hn (hq ▸ aq)) ag hv
  have cut (g:GI) (hg:g∈cutGroup χ) (hy:InQ Q g) (hb:g • v≠v) : X g=0:=
    hX g hg ⟨Q,hQ,hnr,hy⟩ (fun _ hk hky=>hb (eq hk hky))
  have hm:(ρ s).val∈cutGroup χ:=by rw [←cut_fixing];exact (ρ s).property
  have hz:=cut _ ((cutGroup χ).mul_mem hm hx) (atInertia_mul Q hs hx')
    (by rw [mul_smul,eq hl hl'];exact hw)
  funext j
  have hz₀:=congrFun hz (j-b (ρ s).val)
  rw [h.law _ hm _ hx,cut _ hm hs hw] at hz₀
  simp only [Pi.zero_apply,add_zero,sub_add_cancel] at hz₀
  have hz':=congrArg (act m (ρ s).val⁻¹) hz₀
  rw [←act_mul,inv_mul_cancel,act_one,show act m (ρ s).val⁻¹ 0=0 from
    map_zero (actHom m (ρ s).val⁻¹)] at hz'
  exact hz'

theorem paid_none (a:GI) (Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    (hx:∀g∈cutGroup χ,AtInertia p g→X g=0):
    paid (subPlace (cutGroup χ) p a) (b ∘ atVertex p a) e
      (restrictAt (vertex p) a X) {g|InQ Q (atVertex p a g)}:=by
  apply paid.of_zero
  intro g hg hi
  funext j
  change twistedPoint (vertex p) a m (X (atVertex p a g) j)=0
  rw [hx (atVertex p a g) hg ⟨Q,inferInstance,inferInstance,hi⟩,
    Pi.zero_apply,map_zero]

theorem free_invoice (hρ:Function.Surjective ρ) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (ho:p≠2) (hn:p∉S) (hr:¬p∣r)
    (hx:Thread (cutGroup χ) b e X) (hy:Thread (cutGroup χ) b e Y)
    (hX:QuietOn χ r S X) (hY:QuietOn χ r S Y) (C:ℕ) (a:GI):
    Invoice (cutGroup χ) b e C X Y p a:=by
  obtain ⟨Q,hq,hp',hs⟩:=chosen_prime (p:=p) a
  refine ⟨0,0,Nat.zero_le C,?_⟩
  rw [pow_zero,one_smul,one_smul]
  exact Or.inr ⟨Q,hq,hp',hs,
    paid_none a Q (fun g hg=>hx.calm hX hρ hS ho hn hr hg),
    paid_none a Q (fun g hg=>hy.calm hY hρ hS ho hn hr hg)⟩

theorem anchor_outside (A:Anchor χ ρ) {g:GI} (hg:g∈cutGroup χ)
    (h:Off (2*(r:ZI)) g) (h':∀q∈S,¬AtInertia q g):
    A.pull g∈outside ρ r S:=by
  change Off (2*(r:ZI)) (ρ (A.pull g)).val ∧ ∀q∈S,¬AtInertia q (ρ (A.pull g)).val
  rw [A.on_cut g hg]
  exact ⟨h,h'⟩

theorem strand_quiet (A:Anchor χ ρ)
    (hx:Strict (m:cutField χ) s v (outside ρ r S) F P e R)
    (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (a:I→AdjoinRoot P) (c:AdjoinRoot P):
    QuietOn χ r S (strand A i m a R c):=by
  intro g hg h h'
  funext j
  simp only [strand,hx.outside _ (anchor_outside A hg h h'),AddMonoidHom.zero_apply,map_zero,Pi.zero_apply]

theorem opposite_quiet (A:Anchor χ ρ) (sm:Sample l ε m)
    (hB:divisors (bad m) ⊆ S) (Y:I→Geom m)
    (hy:Thread (cutGroup χ) b e (shiftedPair m b Y))
    (hz:∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0):
    QuietOn χ r S (shiftedPair m b Y):=by
  intro g hg h h'
  funext j
  have ht:=anchor_outside A hg h h'
  have hk:=hy.apt g hg j
  rw [shiftedPair,hz g hg ht,add_zero] at hk ⊢
  rw [←A.on_cut g hg] at hk ⊢
  exact Clocks.off_difference sm hB ht (Y j) hk

set_option maxHeartbeats 250000 in
theorem roll_quiet (A:Anchor χ ρ)
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic} {θ₀:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:(cutField χ).fixingSubgroup→*Digit (height r)} {ψ₀:cutGroup χ→*Digit (height r)}
    {z:(cutField χ).fixingSubgroup} (hθ:Visible (cutField χ).fixingSubgroup S θ)
    (hs:Signed r z ψ)
    (ht':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→θ x=θ₀ y)
    (hψ':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→ψ x=ψ₀ y)
    (u:ℤ_[2]ˣ) (n:ℕ) (g:GI) (hg:g∈cutGroup χ) (ha:A.pull g∈outside ρ r S):
    roll θ₀ r ψ₀ u n g=0:=by
  obtain ⟨hu,hv⟩:=directions ha hθ hs
  let y:cutGroup χ:=⟨g,hg⟩
  have he:(ρ (A.pull g)).val=y.val:=A.on_cut g hg
  rw [roll_value u n g hg]
  change (PadicInt.toZModPow (n+1) (u.val*(θ₀ y).toAdd),(ψ₀ y).toAdd)=_
  rw [←ht' _ y he,←hψ' _ y he,hu,hv]
  change (PadicInt.toZModPow (n+1) (u.val*0),(0:ZMod (2^height r)))=(0,0)
  rw [mul_zero,map_zero]

end ReciprocalSums.DescentCohomology.Braid
end
