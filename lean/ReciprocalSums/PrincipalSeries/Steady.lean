import ReciprocalSums.PrincipalSeries.Mirror
import ReciprocalSums.PrincipalSeries.Release
import ReciprocalSums.PrincipalSeries.Flare

/-! An actual mirror Kummer row carries its own rank certificate,
even after changing from a depth-e division point to a smaller slot b.
The same X, division point, dial, local action and prime are used
throughout.  No nonvanishing of the original point is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m:ℚ} {I J V:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing V] [Algebra O V] {e n:ℕ} {b:Γ ℚ→I} {s:G₂→I}
    (M:Dial J V) (a:I→V) {X:Γ ℚ→I→Geom m} (hX:Thread (cutGroup χ) (-b) e X)

def damping (n:ℕ) : O := (2:O)^(2*(n+2))*4

theorem damping_ne (n:ℕ) : damping n ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)

def PricedAt (n e:ℕ) (z:V) (loc:G₂→cutGroup χ) (L:cutGroup χ→V)
    (row:cutGroup χ→V→+Geom m) : Prop :=
  ∀d:ℕ, d ≤ e → ∀ c:V, ∀w:V→+Geom m, (∀t,(2:ℕ)^d • w t=0) →
    (∀σ:G₂,∀t:V,(2:ℕ)^(e-d) • row (loc σ) (c*t) =
      act m (loc σ).val (w (L (loc σ)*t)) - w t) →
    (2:V)^d ∣ damping n • (c*z)

theorem remove_depth (B:Module.Basis J O V) {d e:ℕ} (hd:d ≤ e) {v:V}
    (h:(2:V)^e ∣ (2:V)^(e-d)*v) : (2:V)^d ∣ v := by
  letI : Module.Free O V := Module.Free.of_basis B
  obtain ⟨w,hw⟩ := h
  refine ⟨w,?_⟩
  have hh : ((2:O)^(e-d)) • (v-(2:V)^d*w) = 0 := by
    rw [Algebra.smul_def,map_pow,map_ofNat,mul_sub,←mul_assoc,←pow_add,Nat.sub_add_cancel hd,hw,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by norm_num)))

theorem pay_slot (B:Module.Basis J O V) {d e n:ℕ} (hd:d ≤ e) {c z w:V}
    (hw:(2:V)^e ∣ w-z)
    (hp:(2:V)^e ∣ (2:V)^(e-d)*c * ((2:V)^(2*(n+2)) * (4*w))) :
    (2:V)^d ∣ damping n • (c*z) := by
  apply remove_depth B hd
  rw [Algebra.smul_def,damping,map_mul,map_pow,map_ofNat,map_ofNat]
  have h := dvd_sub hp (dvd_mul_of_dvd_right hw ((2:V)^(e-d)*c*((2:V)^(2*(n+2))*4)))
  convert h using 1
  ring

theorem exact_at (d:ℕ) (hd:d≤e) (c:V) (w:V→+Geom m)
    (hw:∀t,(2:ℕ)^d • w t=0) (l:Γ ℚ) (loc:G₂→cutGroup χ)
    (hloc:∀σ,(loc σ).val=twistedRes dyad l σ) (hs:∀σ,b (loc σ).val=s σ)
    (Y:Board (m:k₂) s e)
    (hY:∀σ j,twistedPoint dyad l m (X (twistedRes dyad l σ) j) = shifted (m:k₂) s Y.val σ j)
    (ha:Wave e a) (ht:Hand s) (hm:(m:k₂)≠0) (h₁:(m:k₂)≠1)
    (h:∀σ:G₂,∀t:V,(2:ℕ)^(e-d) • mirrorLedger M a hX 1 (loc σ) (c*t) =
      act m (loc σ).val (w (a (b (loc σ).val)*t)) - w t) :
    Exact (rotor hm h₁ ha ht) (M.source a ((2:V)^(e-d)*c) Y) := by
  let G : V →+ Geom (m:k₂) := (twistedPoint dyad l m).comp w
  have hG (v:V) : (2:ℕ)^e • G v = 0 := by
    change (2:ℕ)^e • twistedPoint dyad l m (w v) = _
    rw [←map_nsmul,←Nat.sub_add_cancel hd,pow_add,mul_smul,hw,smul_zero,map_zero]
    rfl
  let P : Tangent V (m:k₂) e := AddMonoidHom.mk' (fun v => ⟨G v,hG v⟩)
    (fun v w => Subtype.ext (map_add G v w))
  refine ⟨P,fun σ => ?_⟩
  apply AddMonoidHom.ext
  intro t
  apply Subtype.ext
  have hold : twistedRes dyad l σ ∈ cutGroup χ := (hloc σ) ▸ (loc σ).property
  have hloc' : (⟨_,hold⟩:cutGroup χ)=loc σ := Subtype.ext (hloc σ).symm
  change (M.source a ((2:V)^(e-d)*c) Y σ t).val =
    act (m:k₂) σ (G (a (s σ)*t)) - G t
  have hmul : ((2:V)^(e-d)*c)*t = (2:ℕ)^(e-d) • (c*t) := by
    rw [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  rw [←mirrorLedger_local M a hX _ l Y hY σ hold,hloc',mirrorLedger_scale,hmul,map_nsmul,h,hs,hloc,
    map_sub]
  exact congrArg (fun Q:Geom (m:k₂) => Q-G t) (twisted_action dyad l σ (w (a (s σ)*t)))

theorem price_at (l:Γ ℚ) (loc:G₂→cutGroup χ)
    (hloc:∀σ,(loc σ).val=twistedRes dyad l σ) (hs:∀σ,b (loc σ).val=s σ)
    (Y:Board (m:k₂) s e)
    (hY:∀σ j,twistedPoint dyad l m (X (twistedRes dyad l σ) j) = shifted (m:k₂) s Y.val σ j)
    (ha:Wave e a) (ht:Hand s) (hm:(m:k₂)≠0) (h₁:(m:k₂)≠1)
    {z:V} (hd:M.Detected hm h₁ ha ht n Y z) :
    PricedAt n e z loc (fun x => a (b x.val)) (mirrorLedger M a hX 1) := by
  obtain ⟨w,hw,hw'⟩:=hd
  intro d hd c v hv hb
  exact pay_slot M.b hd hw (hw' _ (exact_at M a hX d hd c v hv l loc hloc hs Y hY ha ht hm h₁ hb))

end ReciprocalSums.DescentCohomology.Braid
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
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


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

open Solving
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire

variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
variable {P₀:I (n+1)→Tape} {j:ℕ} {π:ArithmeticFiber n}


open ReciprocalSums.DescentCohomology.Braid ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower

theorem Sail.true_price
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (ht:Continuous θ) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hdial:Dialed χ b₀ θ u c₀)
    (hZ:NormalLog (m:=m) Z) (hm:m≠0) (hl:m≠1)
    (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g):
    ∀e:ℕ,∀ᶠ i in U₀,
    ∃P D':Address n (height (r₀ i))→Geom m,
      (∀j,(2:ℕ)^e • D' j=P j) ∧
      (∀g∈cutGroup χ,∀j,act m g (P j)=P (j+roll θ (r₀ i) (η i) u n g)) ∧
      ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e (L₀.unbeam u j (height (r₀ i))) ∧
      (dial L₀ hj).Priced (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
        (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl)
        (fun g=> -ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n g)
        (fun j=>branchAt m b₀ (P (-j))) (L₀.unbeam u j (height (r₀ i)))
        (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))) (n+1) e:=by
  intro e
  let b := (ReciprocalSums.OnePlace.scale u.val).comp θ
  let t := branchMap hs b₀ ((shave (n+1)).comp b)
  obtain ⟨B,ζ,α,γ,f,v',hζ,mark,hf,hfix,hv,hfed,hd⟩:=h
  obtain ⟨k,hk,hp,ρ,he,hb⟩:=hdial
  have hCb:Continuous b:=(ReciprocalSums.OnePlace.scale_cont _).comp ht
  have he':Measured n ζ t:=ReciprocalSums.EllipticCurves.Tower.Binary.Duo.measured hs b₀ hCb he hb hζ
  have hpriced := ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical.price_sheet L₀ hj φ hφ
    (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
    (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl)
    true sm he' mark hζ hv hZ hd e
  filter_upwards [hfed,hpriced,hh.eventually (L₀.turns hj e)] with i hfed' hprice hperiod
  obtain ⟨_,_,_,_,_,_,P,D',hD,hP,hB⟩:=hfed'.actual e
  rw [hB] at hprice
  exact ⟨P,D',hD,hP,⟨L₀.unbeam_origin u j _,L₀.unbeam_law u hperiod⟩,hprice⟩


open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned Anchor)
variable {S:Finset ℕ} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ₁:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ₁:∀i,(cutField χ).fixingSubgroup→*Digit (height (r₀ i))}
    {F₁ F₂:cutField χ→+*k₂} {a₀ b₂:GI}

theorem Sail.deposit
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (A:Anchor χ ρ₁) (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ₁)
    (ha:Aligned ι F₁ a₀) (hb:Aligned ι F₂ b₂) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hθ:Visible (cutGroup χ) S θ)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→T y=θ z)
    (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hψ:∀ᶠ i in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ i) a ∧ Signed (r₀ i) a (φ₁ i)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ₁ i y=η i z)
    (hdial:Dialed χ b₀ θ u c₀) (hZ:NormalLog (m:=m) Z) (hm:m≠0) (hl:m≠1)
    (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g) :
    ∃loc:G₂→cutGroup χ,(∀σ,A.pull (loc σ).val=resGal F₂ σ) ∧
    ∀e:ℕ,∀ᶠ i in U₀,
      let μ := fun x:cutGroup χ => ReciprocalSums.DescentCohomology.Radial.phase (L₀.raised j) (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ₁ T (r₀ i)))
        (ReciprocalSums.DescentCohomology.Artin.project ((φ₁ i).comp ρ₁)) (A.pull x.val)
      ∃g:cutGroup χ→L₀.space j→+Geom m,
        (∀t, Loc (fun x => g x t)) ∧ (∀x t,(2:ℕ)^e • g x t=0) ∧
        (∀x y t,g (x*y) t=g x t+act m x.val (g y (μ x*t))) ∧
        PricedAt (n+1) e (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))) loc μ g := by
  let loc:G₂→cutGroup χ := fun σ =>
    ⟨twistedRes ReciprocalSums.EllipticCurves.Tower.Binary.dyad b₂⁻¹ σ,return_inside he hb σ⟩
  refine ⟨loc,fun σ => hb.at_return A he σ,fun e => ?_⟩
  filter_upwards [h.true_price hθ.1 hh hdial hZ hm hl L₀ hj φ hφ e,
    hh.eventually (eventually_ge_atTop (n+1)),hψ] with i hprice hheight hψ'
  obtain ⟨P,D',hD,hP,hw,hd⟩:=hprice
  obtain ⟨⟨j₀,he',hη'⟩,hψ''⟩:=hψ'
  obtain ⟨v,_,hv⟩:=signed_to_cut he' hη' hψ''
  obtain ⟨Y,hY,ht,hg,R,hR,hlocal⟩:=same_table he ha hb hF hbb
    (roll_motion hθ.1 hv.1 u hheight) (roll_reflects hθ hv u n)
    (roll_gauge he ha hbb hs ht' hψ'' u n) hD hP
  have heq := fun x:cutGroup χ => roll_actual A ht' hψ'' u hheight L₀ j x.val x.property
  let a := L₀.unbeam u j (height (r₀ i))
  let M := dial L₀ hj
  refine ⟨mirrorLedger M a hY 1,mirrorLedger_near M a hY 1,mirrorLedger_cap M a hY 1,?_,?_⟩
  · intro x y t
    dsimp only
    rw [←heq x]
    exact mirrorLedger_law M a hY hw 1 x y t
  · have hc := price_at M a hY b₂⁻¹ loc (fun _ => rfl) (fun σ => congrFun hg σ)
      R hlocal hw ht (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm)
      (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl) (hd hw ht R hR)
    exact (congrArg (fun l=>PricedAt (n+1) e _ loc l (mirrorLedger M a hY 1)) (funext heq)).mp hc


end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end


/-! Coherent finite columns, their common specialization, and exact
local testing before passing to the residue field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 340000
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {I J R:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {m:ℚ} {U:Axes (Geom m)}
    {a:I→ℕ} {lam0:(I→cutGroup χ)→R} {L:I→cutGroup χ→R}
    {g:I→cutGroup χ→R→+Geom m}

structure Tracks (u:Ultrafilter I) (a:I→ℕ) (L:I→cutGroup χ→R) (g:I→cutGroup χ→R→+Geom m) : Prop where
  near : ∀ᶠ i in (u:Filter I), ∀ t, Loc (fun x => g i x t)
  capped : ∀ᶠ i in (u:Filter I), ∀ x t,(2:ℕ)^(a i) • g i x t=0
  law : ∀ᶠ i in (u:Filter I), ∀ x y t, g i (x*y) t = g i x t + move m x (g i y (L i x*t))

def register (U:Axes (Geom m)) (u:Ultrafilter I) (a:I→ℕ)
    (g:I→cutGroup χ→R→+Geom m) (z:World χ I R) : V O :=
  residue U u a (fun i => g i (z.1 i) z.2)

theorem Tracks.staged {U:Axes (Geom m)} (h:Tracks u a L g) :
    register U u a g ∈ ReciprocalSums.DescentCohomology.Shore.staged χ R u := by
  intro v
  let d : I → cutGroup χ → V O := fun j x l => (integral U (a j) (g j x v) l:O)
  have hd : ∀ᶠ j in (u:Filter I), Continuous (d j) := by
    filter_upwards [h.near] with j hj
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hj v x] with y hy
    dsimp only [d]
    rw [hy]
  refine ⟨fun j => if Continuous (d j) then d j else (fun _ => 0), ?_, ?_⟩
  · intro j
    dsimp only
    split
    · assumption
    · exact continuous_const
  · intro x
    have ht : Tendsto (fun j => d j (x j)) (u:Filter I) (𝓝 (register U u a g (x,v))) :=
      tendsto_pi_nhds.mpr fun l => toU u _
    exact ht.congr' (hd.mono fun _ hj => by simp only [hj,ite_true])

theorem Tracks.inside (h:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀ x:I→cutGroup χ,Near u (fun i => L i (x i)) (lam0 x)) :
    register U u a g ∈ envelope U u lam0 ∅ := by
  have hT (x:I→cutGroup χ) : ∀ᶠ i in (u:Filter I), ∀ t, (2:ℕ)^(a i) • g i (x i) t=0 :=
    h.capped.mono fun i hi => hi (x i)
  have hB (x:I→cutGroup χ) (z:I→R) :
      BoundedAt u a (fun j=>g j (x j) (z j)) :=
    (hT x).mono fun j hj=>hj (z j)
  refine ⟨fun x z w=>?_,fun x y z=>?_,by simp⟩
  · change residue U u a (fun i=>g i (x i) (z+w))=_
    simp only [map_add]
    exact residue_add U ha (hB x (fun _=>z)) (hB x (fun _=>w))
  · let b := fun j=>L j (x j)*z
    have h₀:Near u (fun _=>z) z:=fun _=>Eventually.of_forall fun _=>by rw [sub_self];exact dvd_zero _
    have h₁:Near u b (lam0 x*z):=(hl x).mul h₀
    have hact:BoundedAt u a (fun j=>move m (x j) (g j (y j) (b j))):=by
      filter_upwards [hT y] with j hj
      rw [←map_nsmul,hj,map_zero]

    have hsum:BoundedAt u a (fun j => g j (x j) z + move m (x j) (g j (y j) (b j))):=by
      filter_upwards [hT x,hact] with j hj hj'
      rw [smul_add,hj,hj',add_zero]
    unfold register
    rw [←h₁.unchanged U ha (fun j=>g j (y j)) (hT y),←residue_action U ha (hB y b) x,
      ←residue_add U ha (hB x (fun _=>z)) hact]
    apply (residue_iff U ha (hB (x*y) (fun _=>z)) hsum).mpr
    intro e
    filter_upwards [h.law] with j hj
    exact congrArg ((2:ℕ)^(a j-e) • ·) (hj (x j) (y j) z)


/- Normalize at one and the same square.  The adjugate correction can
be implemented entirely by right-translation in the source group, so
no extra continuity hypothesis on the limiting character is required. -/

variable {f:World χ I R→V O}

def around (h:I→cutGroup χ) (f:World χ I R→V O) (w:World χ I R) : V O :=
  f (w.1*h,w.2) - f w - f (h,w.2)

theorem around_staged (hf:f ∈ staged χ R u) (h:I→cutGroup χ) :
    around h f ∈ staged χ R u := by
  intro t
  obtain ⟨p,hp,ht⟩ := hf t
  refine ⟨fun i x => p i (x*h i) - p i x - p i (h i),?_,?_⟩
  · intro i
    exact (((hp i).comp (continuous_id.mul continuous_const)).sub (hp i)).sub continuous_const
  · intro x
    exact ((ht (x*h)).sub (ht x)).sub (ht h)

theorem around_inside (hf:f ∈ envelope U u lam0 ∅) (h:I→cutGroup χ) :
    around h f ∈ envelope U u lam0 ∅ := by
  refine ⟨fun x v w=>?_, fun x y v=>?_,by simp⟩
  · simp only [around,hf.1]
    abel
  · simp only [around,mul_assoc,hf.2.1 x,mulVec_sub]
    abel

def orientAt (U:Axes (Geom m)) (u:Ultrafilter I) (h:I→cutGroup χ)
    (f:World χ I R→V O) : World χ I R→V O :=
  let T := TateImage.limit u (overCut U χ) h
  (T+1).det • f + T.trace • around h f + around (h*h) f

theorem orientAt_staged (hf:f ∈ staged χ R u) (h:I→cutGroup χ) :
    orientAt U u h f ∈ staged χ R u := by
  unfold orientAt
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hf)
    (Submodule.smul_mem _ _ (around_staged hf h))) (around_staged hf (h*h))

theorem adj_diag (T:Matrix (Fin 2) (Fin 2) O) :
    (T+1).adjugate = T.trace • (1:Matrix (Fin 2) (Fin 2) O) + (1-T) := by
  rw [adjugate_fin_two,trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> ring

def offset (U:Axes (Geom m)) (u:Ultrafilter I) (h:I→cutGroup χ) (f:World χ I R→V O) :
    R → V O := fun v => (TateImage.limit u (overCut U χ) h+1).adjugate *ᵥ f (h,v)

theorem offset_value (hf:f ∈ envelope U u lam0 ∅)
    (h:I→cutGroup χ) (hh:lam0 h = -1) (v:R) :
    offset U u h f v = (TateImage.limit u (overCut U χ) h).trace • f (h,v) + f (h*h,v) := by
  have hz : f (h,0) = 0 := by simpa using (hf.1 h 0 0).symm
  have hb : f (h,-v) = -f (h,v) := eq_neg_of_add_eq_zero_left
    (by rw [← hf.1 h,neg_add_cancel,hz])
  rw [offset,adj_diag,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
      hf.2.1 h h,hh,neg_one_mul,hb,Matrix.mulVec_neg,sub_eq_add_neg]

theorem orientAt_value (hf:f ∈ envelope U u lam0 ∅)
    (h:I→cutGroup χ) (hh:lam0 h = -1) (x:I→cutGroup χ) (v:R) :
    orientAt U u h f (x,v) =
      (TateImage.limit u (overCut U χ) h+1).det • f (x,v) +
      (TateImage.limit u (overCut U χ) x *ᵥ offset U u h f (lam0 x*v) - offset U u h f v) := by
  simp only [orientAt,Pi.add_apply,Pi.smul_apply,around,hf.2.1 x,offset_value hf h hh,
    Matrix.mulVec_add,Matrix.mulVec_smul,smul_sub,smul_add]
  abel

theorem orientAt_inside (hf:f ∈ envelope U u lam0 ∅) (h:I→cutGroup χ) (hh:lam0 h = -1) :
    orientAt U u h f ∈ envelope U u lam0 {h} := by
  have hmem : orientAt U u h f ∈ envelope U u lam0 ∅ := by
    unfold orientAt
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hf)
      (Submodule.smul_mem _ _ (around_inside hf h))) (around_inside hf (h*h))
  refine ⟨hmem.1,hmem.2.1,?_⟩
  rintro x hx v
  rw [Set.mem_singleton_iff.mp hx,orientAt_value hf h hh,hh,neg_one_mul]
  have hneg : offset U u h f (-v) = -offset U u h f v := by
    have hz : f (h,0) = 0 := by simpa using (hf.1 h 0 0).symm
    have hb : f (h,-v) = -f (h,v) := eq_neg_of_add_eq_zero_left
      (by rw [← hf.1 h,neg_add_cancel,hz])
    rw [offset,offset,hb,mulVec_neg]
  let T := TateImage.limit u (overCut U χ) h
  have e : (T+1) *ᵥ offset U u h f v = (T+1).det • f (h,v) := by
    change (T+1) *ᵥ ((T+1).adjugate *ᵥ f (h,v)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [hneg,Matrix.mulVec_neg,← e,Matrix.add_mulVec,Matrix.one_mulVec]
  abel


variable {H:Type} [Nonempty H]

lemma all_lines (u:Ultrafilter I) (P:I→H→Prop)
    (h:∀x:I→H,∀ᶠ i in (u:Filter I),P i (x i)) :
    ∀ᶠ i in (u:Filter I),∀t:H,P i t := by
  classical
  have hs : ∀i,∃t:H,P i t → ∀v:H,P i v := by
    intro i
    by_cases hm : ∀v:H,P i v
    · exact ⟨Classical.arbitrary H,fun _ => hm⟩
    obtain ⟨v,hv⟩:=not_forall.mp hm
    exact ⟨v,fun h' => (hv h').elim⟩
  choose x hx using hs
  exact (h x).mono hx

open scoped ReciprocalSums.DescentCohomology.Bank in
lemma by_columns (B:Module.Basis J O R) (v w:R→+Geom m) (b:ℕ)
    (hv:∀t,(2:ℕ)^b • v t=0) (hw:∀t,(2:ℕ)^b • w t=0) (h:∀j,v (B j)=w (B j)) :
    ∀t,v t=w t := by
  have e : v = w := by
    apply fee_linear_inj v w hv hw
    apply B.ext
    exact fun j => Subtype.ext (h j)
  rw [e]; exact fun _ => rfl

def LocalTest (U:Axes (Geom m)) (u:Ultrafilter I) (a:I→ℕ) (L:I→cutGroup χ→R)
    (g:I→cutGroup χ→R→+Geom m) (loc:H→cutGroup χ) (c:R) (w:R→+V O) :=
  ∀b:ℕ,∀ᶠ i in (u:Filter I),∀σ:H,∀ t:R,
    (2:ℕ)^(a i-b) • g i (loc σ) (c*t) =
      move m (loc σ) (slot U b (w (L i (loc σ)*t))) - slot U b (w t)

theorem Tracks.test (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀ x:I→cutGroup χ,Near u (fun i => L i (x i)) (lam0 x))
    (B:Module.Basis J O R) (loc:H→cutGroup χ) (c:R) (w:R→+V O)
    (hb:∀ z:I→H,∀ t:R,
        register U u a g (loc ∘ z,c*t) =
          TateImage.limit u (overCut U χ) (loc ∘ z) *ᵥ w (lam0 (loc ∘ z)*t) - w t) :
    LocalTest U u a L g loc c w := by
  intro b
  refine all_lines u _ ?_
  intro z
  let x := loc ∘ z
  have hh (t:R) : ∀ᶠ i in (u:Filter I),
      (2:ℕ)^(a i-b) • g i (x i) (c*t) =
        move m (x i) (slot U b (w (L i (x i)*t))) - slot U b (w t) := by
    have hT : BoundedAt u a (fun i => g i (x i) (c*t)) :=
      tr.capped.mono fun i hi => hi (x i) (c*t)
    filter_upwards [residue_event U ha hT b,slot_motion (u:=u) U b x (w (lam0 x*t)),hl x b]
      with i he hσ hi
    have hi' : slot U b (w (L i (x i)*t)) = slot U b (w (lam0 x*t)) :=
      vanish_difference ((slot U b).comp w) (fun _ => slot_tors U b _)
        (by rw [←sub_mul]; exact dvd_mul_of_dvd_left hi t)
    change slot U b (register U u a g (loc ∘ z,c*t)) = _ at he
    rw [← he,hb,map_sub,hσ,hi']
  filter_upwards [ha.eventually (eventually_ge_atTop b),tr.capped,eventually_all.mpr
    (fun j:J=>hh (B j))] with i hi ht hw
  let v : R→+Geom m := (2:ℕ)^(a i-b) • ((g i (x i)).comp (AddMonoidHom.mulLeft c))
  let r : R→+Geom m := (slot U b).comp w
  let v' : R→+Geom m := (move m (x i)).comp (r.comp (AddMonoidHom.mulLeft (L i (x i)))) - r
  refine by_columns B v v' b ?_ ?_ hw
  · intro t
    change (2:ℕ)^b • ((2:ℕ)^(a i-b) • g i (x i) (c*t)) = 0
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le hi,ht]
  · intro t
    change (2:ℕ)^b • (move m (x i) (slot U b (w (L i (x i)*t))) - slot U b (w t)) = 0
    rw [smul_sub,←map_nsmul,slot_tors,slot_tors,map_zero,sub_zero]

/- Local zero after normalisation forces the original CM projection
to have zero specialization. This goes through the actual finite
slot coboundary on every local Galois element, not just on a dense
set of elements chosen in advance. -/

def rebate (U:Axes (Geom m)) (u:Ultrafilter I) (h:I→cutGroup χ)
    (f:World χ I R→V O) (hf:f∈envelope U u lam0 ∅) (c:R) : R→+V O :=
  AddMonoidHom.mk' (fun t => -offset U u h f (c*t)) (fun v w => by
    rw [mul_add,offset,offset,offset,hf.1,Matrix.mulVec_add,neg_add])

theorem Tracks.refund (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀ x:I→cutGroup χ,Near u (fun i => L i (x i)) (lam0 x))
    (B:Module.Basis J O R) (loc:H→cutGroup χ) (c:R)
    (h:I→cutGroup χ) (hh:lam0 h = -1)
    (hb:∀ z:I→H,∀t:R,orientAt U u h (register U u a g) (loc ∘ z,c*t) = 0) :
    LocalTest U u a L g loc ((TateImage.limit u (overCut U χ) h+1).det • c)
      (rebate U u h _ (tr.inside ha hl) c) := by
  have hi := tr.inside (U:=U) ha hl
  apply tr.test ha hl B
  intro z t
  have h₀ := hb z t
  rw [orientAt_value hi h hh] at h₀
  let F:R→+V O := AddMonoidHom.mk' (fun v => register U u a g (loc ∘ z,v))
    (hi.1 (loc ∘ z))
  have hF (r:O) : register U u a g (loc ∘ z,r • (c*t)) =
      r • register U u a g (loc ∘ z,c*t) := scalars U F r (c*t)
  rw [smul_mul_assoc,hF,eq_neg_of_add_eq_zero_left h₀]
  change _ = _ *ᵥ (-offset U u h _ (c * (lam0 (loc ∘ z) * t))) - (-offset U u h _ (c*t))
  rw [mul_left_comm c,Matrix.mulVec_neg]
  abel

variable {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {A:Anchor χ ρ} {F:cutField χ→+*k₂}

theorem Tracks.balance (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀ x:I→cutGroup χ,Near u (fun i => L i (x i)) (lam0 x))
    (B:Module.Basis J O R) (loc:G₂→cutGroup χ)
    (hloc:∀σ,A.pull (loc σ).val=resGal F σ)
    {n:ℕ} {z:R} (hp:∀ᶠ i in (u:Filter I),PricedAt n (a i) z loc (L i) (g i))
    (hm:m≠0) (h₁:m≠1)
    (h:I→cutGroup χ) (hh:lam0 (h*h) = -1)
    (c:R) (hb:∀ x ∈ strictSet A u F,∀t:R,orientAt U u (h*h) (register U u a g) (x,c*t)=0) :
    c*z=0 := by
  letI : Module.Free O R := Module.Free.of_basis B
  let y := h*h
  let δ := (TateImage.limit u (overCut U χ) y + 1).det
  have hδ : δ ≠ 0 := by
    intro hdet
    obtain ⟨w,hw,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Matrix.add_mulVec,Matrix.one_mulVec] at he
    exact hw (square_kernel U hm h₁ h w (eq_neg_of_add_eq_zero_left he))
  let w := rebate U u y _ (tr.inside ha hl) c
  have ht : LocalTest U u a L g loc (δ • c) w := tr.refund ha hl B loc c y hh
    (fun v => hb (loc ∘ v) (Eventually.of_forall fun i=>⟨v i,hloc _⟩))
  let v := damping n • ((δ • c)*z)
  have hx : Near u (fun _ => v) (0:R) := by
    intro d
    filter_upwards [ha.eventually (eventually_ge_atTop d),hp,ht d] with i hi hc hw
    rw [sub_zero]
    exact hc d hi _ ((slot U d).comp w) (fun t => slot_tors U d _) hw
  have hy : Near u (fun _ => v) v := fun _ =>
    Eventually.of_forall fun _ => by rw [sub_self]; exact dvd_zero _
  have he : damping n • ((δ • c)*z) = 0 := hy.unique B hx
  rw [smul_mul_assoc] at he
  exact (smul_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (damping_ne n))).resolve_left hδ

end ReciprocalSums.DescentCohomology.Shore
end
