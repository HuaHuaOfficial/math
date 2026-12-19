import ReciprocalSums.ModularForms.CrossHFront
import ReciprocalSums.ModularForms.CrossHDuet
import ReciprocalSums.Cohomology.CrossMHarbour
import ReciprocalSums.DescentConditions.CrossDGlide

/-! Propagate the same clock, finite cut and dyadic disk key through every Euler deletion. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob GI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.RayClassGroups (Signed height)
open CM.AxisPair.Angle (address)
open CM.AxisPair.Integral (pile pile_equivariant pile_sum)
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Pulse (Dialed)
open IsLocalRing PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open ReciprocalSums.Frobenius (ZI)
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
open ReciprocalSums.EllipticCurves.Center (cut_fixing)
open CM.AxisPair.Pulse (oldTooth trimAt unbeam tape_unbeam erase_map)
open CM.AxisPair.Angle (both inertia_quiet)
open Angle (raised)
variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {α β δ:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→ReciprocalSums.DescentCohomology.Ink.I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (α:K₂) (β:K₂)→+K₂}
    {F:Sheet O} {c:ReciprocalSums.DescentCohomology.Ink.I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α₁:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tate.U (n+1)} {γ:ReciprocalSums.DescentCohomology.Ink.I (n+1)→G₂}

variable {sm:RadicalFrame α β}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:ReciprocalSums.DescentCohomology.Ink.I (height r)→Geom (α:k₂) (β:k₂)} {C:ReciprocalSums.DescentCohomology.Ink.I (height r)→O}
omit [NeZero N] [Algebra.IsQuadraticExtension ℤ (𝓞 W)] in
theorem Fed.clock {B:ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I (height r)→Geom (α:k₂) (β:k₂)}
    (h:Fed sm hs b₀ r n X J ιc π₀ z D b E ξ Y B) (hr:Odd r) :
    IsLocallyConstant (branchMap hs b₀ ξ) ∧ (∀σ∈inertia,branchMap hs b₀ ξ σ=1):=by
  obtain ⟨x,φ,hx,hφ,_,halign,_⟩:=h
  obtain ⟨_,y,ψ,_,hh,_,hψ⟩:=ReciprocalSums.DescentCohomology.Stage.signed_along (cut_fixing χ) hx hφ
  have hs':ψ=ξ:=by
    apply MonoidHom.ext
    intro a
    let ax:(cutField χ).fixingSubgroup:=⟨a.val,by rw [cut_fixing];exact a.property⟩
    exact (hh ax a rfl).symm.trans (halign ax a rfl)
  subst ψ
  exact ⟨branch_lc hs b₀ _ hψ.1,fun σ hσ=>inertia_quiet hr hψ
    ⟨_,cut_send hs b₀ σ⟩ (local_inertia b₀ hσ)⟩

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→O}
    {Y₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)} {W₀:ℕ→Sheet O}

variable {J₀:Type} {c':Oˣ}

theorem shifted_back (d₀:Disk.Key α)
    (T:Angle.Table X.o X.πN π₀ ιc X.S.e R' P
      (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' J 1 z b L a ψ)
    (M:Model) (V:Fibre X.S.e X.o n)
    (hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (b₀:GI) :
    Shift (branchMap hs b₀ (both n b ψ))
      ((Disk.overA d₀ β).symm ∘ (branchAt α β b₀ ∘ Angle.groupRow X.o X.πN ιc M R' P L a z α β V)) := by
  intro σ i
  exact (Disk.back_act d₀ b₀ σ (Angle.groupRow X.o X.πN ιc M R' P L a z α β V i)).trans
    (congrArg (Disk.back β d₀ b₀) (lower_row (sm:=sm) T M V ⟨_,cut_send hs b₀ σ⟩ i))

theorem Sail.fresh (pk:Packet α β)
    {P₀:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tape} {l:List J₀} {δ:J₀→Numerator} {g v₀:J₀→cutGroup χ}
    (hP:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c' P₀)
    (hC:Continuous θ) (hd:Dialed χ b₀ θ u c')
    (hr:∀ᶠ i in U₀,Odd (r₀ i)) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (M:Model)
    (hv₀:∀ᶠ i in U₀,∀j,trimAt u θ (η i) n (v₀ j)= -trimAt u θ (η i) n (g j))
    (hl:∀ᶠ i in U₀,∀(P:Split (𝓞 W) (r₀ i)) (R':Reps (𝓞 W) N (r₀ i)),
      R'.rep=X.R.rep→∀j,(1:ℤ) • raised ιc J α β 1 X.o X.πN R' P (D (n+1)) j=
        front α β l δ g ((2:ℤ) • raised ιc M α β 1 X.o X.πN R' P (D (n+1)) j)) :
    ∃(Y':∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)) (P':ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tape),
      Sail sm hs b₀ X M ιc π₀ z D u θ r₀ E₀ η Y' U₀ Z n c' P' ∧
      ∀h₂:(2:O)∈maximalIdeal O,ReciprocalSums.DescentCohomology.Ink.live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P₀)=
        ReciprocalSums.DescentCohomology.Ink.live h₂ n (cascade l δ (toothLimit ∘ oldTooth θ η U₀ n ∘ v₀))*2*
        ReciprocalSums.DescentCohomology.Ink.live h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp P') := by
  obtain ⟨B,ζ,α₁,γ,f,v',hζ,mu,hf,hfix,hv,hB,d₀,L₀,hL₀,heq,hR⟩:=hP
  let down:=(Disk.overA d₀ β).symm.toAddMonoidHom
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  let t:=branchMap hs b₀ ((shave (n+1)).comp b)
  let p':=fun i=>branchMap hs b₀ (η i)
  have hCb:Continuous b:=(ReciprocalSums.OnePlace.scale_cont _).comp hC
  have hd₀:∀ᶠ i in U₀,IsLocallyConstant (p' i) ∧ (∀σ∈inertia,p' i σ=1):=by
    filter_upwards [hB,hr] with i hi hi'
    exact hi.clock hi'
  let H (i:ℕ) (Y':ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂))
      (B':ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂))
      (x:ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→O) : Prop :=
    Fed sm hs b₀ (r₀ i) n X M ιc π₀ z D b (E₀ i) (η i) Y' B' ∧
    CM.AxisPair.Pulse.Recovered (β/α) n (height (r₀ i)) L₀ (down ∘ B') (combine t (p' i)) γ ζ c' f v' x ∧
    B i=eraseAt l δ (trimAt u θ (η i) n ∘ v₀) ((2:ℤ) • B')
  have H₀:∀ᶠ i in U₀,∃Y' B' x,H i Y' B' x:=by
    filter_upwards [hB,hd₀,hh.eventually (eventually_ge_atTop (n+1)),hv₀,hl]
       with i hi hi' hhi hvi hli
    obtain ⟨a₀,φ,hx,hφ,ha,he,P,R,L,a,hrep,T,hj,_,hY⟩:=hi
    have T':=same_label (sm:=sm) hCb T M
    let Y':=branchAt α β b₀ ∘ CM.AxisPair.Integral.pile (CM.AxisPair.Angle.address L a) (Angle.pay ιc M α β 1 X.o π₀ R P)
    let B':=branchAt α β b₀ ∘ Angle.groupRow X.o X.πN ιc M R P L a z α β (D (n+1))
    obtain ⟨x,hx'⟩:=CM.AxisPair.Pulse.node_row_recovered pk.node_depth hd hζ mu hf hfix hv hL₀ hhi hi'.2
      (shifted_back (sm:=sm) d₀ T M (D (n+1)) hs b₀)
    refine ⟨Y',B',x,⟨a₀,φ,hx,hφ,ha,he,P,R,L,a,hrep,T',hj,rfl,rfl⟩,hx',?_⟩
    have hp:=local_erase (sm:=sm) T M (D (n+1)) hs b₀ l δ g 1 2 (hli P R hrep)
    have hw:trimAt u θ (η i) n ∘ v₀=(fun j=> -trimAt u θ (η i) n (g j)):=funext hvi
    rw [hY,hw]
    have hmul:branchAt α β b₀ ∘ ((2:ℤ) • Angle.groupRow X.o X.πN ιc M R P L a z α β (D (n+1)))=
        (2:ℤ) • B':=by
      funext i
      simp only [Function.comp_apply,Pi.smul_apply,map_zsmul,B']
    dsimp only at hp
    rw [one_zsmul,hmul] at hp
    exact hp
  have ex (i:ℕ):∃Y' B' x,(∃Y' B' x,H i Y' B' x)→H i Y' B' x:=by
    by_cases ha:∃Y' B' x,H i Y' B' x
    · obtain ⟨Y',B',x,h⟩:=ha
      exact ⟨Y',B',x,fun _=>h⟩
    exact ⟨0,0,0,fun h=>False.elim (ha h)⟩
  choose Y' B' x hx using ex
  have HL:∀ᶠ i in U₀,H i (Y' i) (B' i) (x i):=H₀.mono fun i hi=>hx i hi
  obtain ⟨P',hP'⟩:=across (N:=n+1) (h:=fun i=>height (r₀ i)) (fun i=>beam u (x i)) U₀
  have ht (j:ReciprocalSums.DescentCohomology.Ink.I (n+1)) : Tendsto (fun i=>ReciprocalSums.DescentCohomology.Ink.stamp (fun k=>x i (j,k))) U₀
      (𝓝 (P' (unbeam u (n+1) j))) := by
    exact (tendsto_pi_nhds.mp hP' (unbeam u (n+1) j)).congr'
      (Eventually.of_forall fun i=>(tape_unbeam u (x i) j).symm)
  have hread:CM.AxisPair.Pulse.DeepReads (β/α) n f v' L₀ γ ζ c' (fun i=>height (r₀ i)) U₀ t p'
      (fun i=>down ∘ B' i) P' u:=by
    intro k hk
    exact node_fixed_strait (γ:=γ) (ζ:=ζ) (c:=c') pk.node_depth hf hv hL₀ hh t p'
      (fun i=>(2:ℕ)^(n+1) • framed (β/α) (down ∘ B' i)) x (fun j=>P' (unbeam u (n+1) j)) ht hd₀
      (HL.mono fun _ hi=>hi.2.1) hk
  refine ⟨Y',P',⟨B',ζ,α₁,γ,f,v',hζ,mu,hf,hfix,hv,HL.mono (fun _ hi=>hi.1),
      d₀,L₀,hL₀,heq,hread⟩,fun h₂=>?_⟩
  refine CM.AxisPair.Pulse.DeepReads.node_identify (hs:=hs) (B:=fun i=>down ∘ B i) (B':=fun i=>down ∘ B' i)
      pk.node_depth hd hζ mu hf hfix hv hL₀ ?_ h₂ hR hread
  refine HL.mono ?_
  intro i hi
  change down ∘ B i=eraseAt l δ (trimAt u θ (η i) n ∘ v₀) ((2:ℤ) • (down ∘ B' i))
  rw [hi.2.2,erase_map]
  have hh' : down ∘ ((2:ℤ) • B' i)=(2:ℤ) • (down ∘ B' i) := by
    funext j
    exact map_zsmul down _ _
  rw [hh']

end Pulse
end ReciprocalSums.CrossPrime.Triad

end
