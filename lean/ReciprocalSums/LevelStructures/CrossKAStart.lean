import ReciprocalSums.Cohomology.CrossMGerm
import ReciprocalSums.PrincipalSeries.Start
import ReciprocalSums.Cohomology.CrossMSwitch
import ReciprocalSums.Cohomology.CrossMWash

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "K" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {I J R D:Type} [Fintype J] [Fintype D] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {α β:ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)}
    {a:I→ℕ} {lam0:(I→cutGroup χ)→R} {L:I→cutGroup χ→R}
    {g:I→cutGroup χ→R→+ReciprocalSums.CrossPrime.Triad.Geom α β} {N:Set (I→cutGroup χ)} {f:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O}


variable {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ} {F:cutField χ→+*ℚ_[2]}


open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo
variable {n k r:ℕ} {π:ArithmeticFiber n} (Q:Lens π)
    {s v:I→Γ (cutField χ)→ℕ} {Y:I→cutGroup χ→Q.space k→+ReciprocalSums.CrossPrime.Triad.Geom α β}

theorem true_width {κ:Type} [Field κ] [Algebra O κ]
    (hp:Prime π) (hi:Function.Injective (algebraMap O κ))
    {q:Q.space k →ₐ[O] κ} (hQ:SoleFibre q)
    {lamH:(I→cutGroup χ)→Q.space k}
    {w:World χ I (Q.space k) → ReciprocalSums.EllipticCurves.Evaluation.V O} (hw:w ∈ envelope U u lamH N)
    (hn:w≠0) :
    let t:= AdjoinRoot.mk (Q.raised k) Q.test
    ∃r:ℕ,0<r ∧ r≤k ∧ w∈Killed χ I (t^r) ∧
      (∀a,translates hw a=0 ↔ t^r∣a) ∧
      Module.finrank O (LinearMap.range (translates hw))=r*(2^n*Q.test.natDegree) := by
  intro t
  have hc:=actual_clock Q hp hi q
  obtain ⟨j,hj,h₀,h₁⟩:=depth_exists hc hw hn
  have hker:=measured_ker hc hQ hw h₁ h₀
  refine ⟨j+1,Nat.succ_pos _,hj,fun x a=>congrFun h₁ (x,a),hker,?_⟩
  obtain ⟨B⟩:=Q.register (j+1)
  rw [width_of_ker (Q.fall hj) (Q.fall_surj hj) B hw
    (fun a=>(hker a).trans (Q.fall_ker hj a).symm)]
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  ring

theorem true_cost {κ:Type} [Field κ] [Algebra O κ]
    (hπ:Prime π) (hι:Function.Injective (algebraMap O κ))
    {q:Q.space k →ₐ[O] κ} (hQ:SoleFibre q)
    (tr:Tracks u a (fun j x=>ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) (s j) (v j) (A.pull x.val)) Y)
    (ha:Tendsto a (u:Filter I) atTop)
    (BH:Module.Basis J O (Q.space k))
    (loc:G₂→cutGroup χ) (hloc:∀σ,A.pull (loc σ).val=resGal F σ)
    {z:Q.space k} (hp:∀ᶠ i in (u:Filter I),ReciprocalSums.CrossPrime.Triad.Braid.PricedAt (n+1) (a i) z loc
      (fun x:cutGroup χ=>ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) (s i) (v i) (A.pull x.val)) (Y i))
    (hα:α≠0) (hm:β≠0) (h₁:α≠β)
    (h:I→cutGroup χ) (hh:symbol A BH u s v (h*h)= -1)
    {ν:ℕ} (hv:ν<k)
    (hdeg:0<2^n*Q.test.natDegree)
    (hcost:∀r:ℕ,r≤k→(AdjoinRoot.mk (Q.raised k) Q.test)^r * z=0→
        (k-r)*(2^n*Q.test.natDegree)≤ν*(2^n*Q.test.natDegree)) :
    let t:=AdjoinRoot.mk (Q.raised k) Q.test
    let w:=orientAt U u (h*h) (register U u a Y)
    let muH:=symbol A BH u s v
    ∃ hw:w ∈ envelope U u muH {h*h}, w≠0 ∧
    ∃r:ℕ, 0<r ∧ r≤k ∧ k-ν≤r ∧ w∈Killed χ I (t^r) ∧
      (∀a,translates hw a=0 ↔ t^r∣a) ∧
      Module.finrank O (LinearMap.range (translates hw))=r*(2^n*Q.test.natDegree) := by
  intro t w muH
  have hs:∀x:I→cutGroup χ,Near u
      (fun i=>ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) (s i) (v i) (A.pull (x i).val)) (muH x):=
    fun x=>near_anchor BH u _
  have hw:w∈envelope U u muH {h*h}:=orientAt_inside (tr.inside ha hs) (h*h) hh
  have hpay (b:Q.space k) (hb:∀x t',w (x,b*t')=0) : b*z=0 :=
    tr.balance (U:=U) ha hs BH loc hloc hp hα hm h₁ h hh b (fun x _ t'=>hb x t')
  have hn:w≠0:=by
    intro hz
    have hzero:=hpay (t^0) (fun _ _=>by rw [hz];rfl)
    have hl:=hcost 0 (Nat.zero_le _) hzero
    rw [Nat.sub_zero] at hl
    exact (Nat.mul_lt_mul_of_pos_right hv hdeg).not_ge hl
  obtain ⟨r,hr,hk,hh',hker,hin⟩:=true_width Q hπ hι hQ hw hn
  have hmul:=hcost r hk (hpay _ hh')
  have hle:k-r≤ν:=le_of_not_gt fun h'=> (Nat.mul_lt_mul_of_pos_right h' hdeg).not_ge hmul
  exact ⟨hw,hn,r,hr,hk,by omega,hh',hker,hin⟩

theorem balance_entry
    (hr:r≤k)
    (tr:Tracks u a (fun j x=>ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) (s j) (v j) (A.pull x.val)) Y)
    (ha:Tendsto a (u:Filter I) atTop)
    (BH:Module.Basis J O (Q.space k))
    {J':Type} [Fintype J'] (BL:Module.Basis J' O (Q.space r))
    (loc:G₂→cutGroup χ) (hloc:∀σ,A.pull (loc σ).val=resGal F σ)
    {z:Q.space k} (hp:∀ᶠ i in (u:Filter I),ReciprocalSums.CrossPrime.Triad.Braid.PricedAt (n+1) (a i) z loc
      (fun x:cutGroup χ=>ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) (s i) (v i) (A.pull x.val)) (Y i))
    (hα:α≠0) (hm:β≠0) (h₁:α≠β)
    (h:I→cutGroup χ) (hy:h*h∈strictSet A u F) (hh:symbol A BH u s v (h*h)= -1)
    (hb:∀x t,orientAt U u (h*h) (register U u a Y)
      (x,AdjoinRoot.mk (Q.raised k) Q.test^r*t)=0)
    (d:D→World χ I (Q.space r)→ReciprocalSums.EllipticCurves.Evaluation.V O) (hi:LinearIndependent K (fun i=>rational (d i)))
    (hd:∀i,d i∈envelope U u (symbol A BL u s v) (strictSet A u F))
    (hD:∀i,d i∈ReciprocalSums.DescentCohomology.Shore.staged χ (Q.space r) u)
    (hw:orientAt U u (h*h) (register U u a Y) ∈ envelope U u (symbol A BH u s v) {h*h})
    (hn:orientAt U u (h*h) (register U u a Y) ≠ 0)
    (hwidth:Module.finrank O (LinearMap.range (translates hw))=r*(2^n*Q.test.natDegree))
    {ν:ℕ} (hcost:k*(2^n*Q.test.natDegree)≤ν*(2^n*Q.test.natDegree)+imageRank z)
    (hwage:ν*(2^n*Q.test.natDegree)+(k-r)*(2^n*Q.test.natDegree)<Fintype.card D) :
    let t:=AdjoinRoot.mk (Q.raised k) Q.test
    let W:=whole hw (fun i=>inflateRow (Q.fall hr) (d i))
    Band U u (symbol A BH u s v) {h*h} t r (2^n*Q.test.natDegree)
      (orientAt U u (h*h) (register U u a Y)) W ∧
    2*(k*(2^n*Q.test.natDegree)) < Module.finrank O W+r*(2^n*Q.test.natDegree) := by
  intro t W
  let T:=fun i=>inflateRow (Q.fall hr) (d i)
  let H:=symbol A BH u s v
  obtain ⟨hI,hE,hS⟩:= inflate (Q.fall hr) (Q.fall_surj hr)
    (fall_symbol (s:=s) (v:=v) (u:=u) Q A hr BH BL) d hi hd hD
  have he (i:D) : T i∈envelope U u H {h*h} := by
    exact ⟨(hE i).1,(hE i).2.1,fun x hx => (hE i).2.2 x ((Set.singleton_subset_iff.mpr hy) hx)⟩
  have hk (i:D) (x:I→cutGroup χ) (v₀:Q.space k) : T i (x,t^r*v₀)=0:=by
    change d i (x,Q.fall hr (AdjoinRoot.mk (Q.raised k) Q.test^r*v₀))=0
    rw [(Q.fall_ker hr _).mpr (dvd_mul_right _ _)]
    have h0:=(hd i).1 x 0 0
    rw [add_zero] at h0
    exact add_left_cancel (h0.symm.trans (add_zero _).symm)
  have hs:=orientAt_staged (U:=U) (tr.staged (U:=U)) (h*h)
  obtain ⟨hW,_⟩:=full_band BH hw hs hb hn hwidth T hI he hS hk
  refine ⟨hW,?_⟩
  letI:=hW.finite
  have htr (c:Q.space k) (hc:translates hw c ∈ envelope U u H (strictSet A u F)) : c*z=0:=
    tr.balance (U:=U) ha (fun x=>near_anchor BH u _) BH loc hloc hp hα hm h₁ h hh c hc.2.2
  obtain ⟨f,hf,_,_,hleft,hright⟩:=saturated BH hw hs _ htr T hI hE he hS
  have hmem (i:D ⊕ Fin (imageRank z)) : f i ∈ W := by
    rcases i with i|j
    · rw [hleft]
      exact (le_sup_left : Submodule.span O (Set.range T) ≤ W)
        (Submodule.subset_span (Set.mem_range_self i))
    · obtain ⟨c,hc⟩:=hright j
      rw [hc]
      exact hW.orbit c
  have hrank:Fintype.card (D ⊕ Fin (imageRank z)) ≤ Module.finrank O W := by
    let y:D ⊕ Fin (imageRank z)→W := fun i=>⟨_,hmem i⟩
    have hli : LinearIndependent O y := by
      rw [Fintype.linearIndependent_iff]
      intro c h0
      apply Fintype.linearIndependent_iff.mp (integer_independent hf) c
      have h1:=congrArg W.subtype h0
      simp only [map_sum,map_smul,map_zero] at h1
      exact h1
    exact hli.fintype_card_le_finrank
  rw [Fintype.card_sum,Fintype.card_fin] at hrank
  have hl:=add_width r k ν (2^n*Q.test.natDegree) _ _ hr hcost hwage
  have hall:(2*k-r)*(2^n*Q.test.natDegree)+r*(2^n*Q.test.natDegree)=
      2*(k*(2^n*Q.test.natDegree)):=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega),Nat.mul_assoc]
  omega

end ReciprocalSums.CrossPrime.Triad.Shore
end


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.TateModule ReciprocalSums.Shear Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Moving ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.DescentCohomology.Geometry IsLocalRing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "Dy" => ReciprocalSums.OnePlace.Dyadic
local notation "DX" => ℕ × ℕ
variable {χ : Quad ℚ} {S : Finset ℕ} {θ : cutGroup χ →* Dy}
    {r : ℕ → ℕ} {η : ∀ i, cutGroup χ →* Digit (height (r i))}
    {n d N e : ℕ} {p : ArithmeticFiber n} {L : Lens p}
    {ρ : Γ (cutField χ) →* (cutField χ).fixingSubgroup}
    {s v : ℕ → Γ (cutField χ) → ℕ} {α β : ℚ} {U : Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)}
    {τ : Γ ℚ} {ι : AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {F F₁ : cutField χ →+* ℚ_[2]} {u : Ultrafilter ℕ}
    {C : Type} [CommRing C] [IsLocalRing C]
variable {b:∀j,Γ ℚ→Address n (height (r j))}
    {θ₀:∀j,G₂→Address n (height (r j))}
    {a:∀j,Address n (height (r j))→L.space d}
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:ℕ→Unram.L}
    {Z:ReciprocalSums.CrossPrime.Triad.Points (α:C₂) (β:C₂)→+C₂} {hα:α≠0} {hm:β≠0} {hl:α≠β}


structure InitialRows (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)
    (M:Dial (L.Index d) (L.space d)) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (ι:AA ≃ₐ[cutField χ] Ω (cutField χ)) (F₁ F:cutField χ→+*k₂)
    (s v:ℕ→Γ (cutField χ)→ℕ) (S:Finset ℕ)
    (r:ℕ→ℕ) (u:Ultrafilter ℕ)
    (a:∀j,Address n (height (r j))→L.space d)
    (b:∀j,Γ ℚ→Address n (height (r j)))
    (θ₀:∀j,G₂→Address n (height (r j)))
    (e:ℕ) (Y:Fin (2^e+1)→DX → ReciprocalSums.CrossPrime.Triad.Radial.Tape (α:cutField χ) (β:cutField χ) (L.raised d)) : Prop where
  capped : ∀l j g z,(2:ℕ)^(j.1+1) • Y l j g z=0
  tail : ∀ᶠ j in (twin r u:Filter DX),
    Function.Injective (fun l=>(2:ℕ)^j.1 • Y l j) ∧
    (∀l,ReciprocalSums.CrossPrime.Triad.Radial.Strict (α:cutField χ) (β:cutField χ) (s j.2) (v j.2) (outside ρ (r j.2) S)
      F (L.raised d) (j.1+1) (Y l j)) ∧
    ∃E b₁ m':ℕ,b₁≤E ∧ ∃(X:Fin m' → ReciprocalSums.CrossPrime.Triad.Radial.Tape (α:cutField χ) (β:cutField χ) (L.raised d)) (z:Fin (2^e+1)→Fin m'),
      ReciprocalSums.CrossPrime.Triad.Braid.Cluster A M hα hm hl ι F₁ F (s j.2) (v j.2) (outside ρ (r j.2) S)
        (a j.2) (b j.2) (θ₀ j.2) (E+1) m' X ∧ ∀l,Y l j=(2:ℕ)^b₁ • (X (z l)-X (z 0))

theorem pick_rows (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (M:Dial (L.Index d) (L.space d))
    (hN : N.Prime) (hmod : N%16=7) (hN' : 7<N) (hχ : Cuts (-(N:ℚ)) χ)
    (he : ReciprocalSums.RayClassGroups.Intertwines ι ρ) (hc : Continuous ρ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2) (hr : ∀ j, (r j).Prime)
    (hlong : Tendsto r u atTop) (hd : 0 < d)
    (hpaid:∀c:ℕ,∀ᶠ E:ℕ in atTop,∀ᶠ j in (u:Filter ℕ),
      ReciprocalSums.CrossPrime.Triad.Braid.Crowd A M hα hm hl ι F₁ F (s j) (v j) (outside ρ (r j) S)
        (a j) (b j) (θ₀ j) γ ζ f (x (height (r j))) Z (E+1) (2^(E*e+c))) :
    ∃Y:Fin (2^e+1)→DX → ReciprocalSums.CrossPrime.Triad.Radial.Tape (α:cutField χ) (β:cutField χ) (L.raised d),InitialRows A M hα hm hl ι F₁ F s v S r u a b θ₀ e Y ∧
      ∃(w:ℕ) (D:Fin w→World χ DX (L.space d)→ReciprocalSums.EllipticCurves.Evaluation.V O), e<w ∧
        (∀l,D l∈envelope U (twin r u) (symbol A M.b (twin r u) (s ∘ Prod.snd) (v ∘ Prod.snd))
          (strictSet A (twin r u) F)) ∧
        (∀l,D l∈Submodule.span O (Set.range
          (fun j=>reading A ι U (twin r u) (fun w=>w.1+1) (Y j)))) ∧
        LinearIndependent ℚ_[2] (fun l=>rational (D l)) ∧
        (∀l,D l∈ staged χ (L.space d) (twin r u)) := by
  obtain ⟨Y,⟨hcap,hY⟩,w,D,hv,hf,hspan,hli⟩ :=
    sweep (d:=e) (F:=F) (Q:=L) (s:=s) (v:=v) A ι U hN hmod hN' hχ he hc hS hr hlong hα hm hl hd M.b
      (fun j E l X=>ReciprocalSums.CrossPrime.Triad.Braid.Cluster A M hα hm hl ι F₁ F (s j) (v j) (outside ρ (r j) S)
        (a j) (b j) (θ₀ j) (E+1) l X)
      (fun c=>(hpaid c).mono fun _ h=>h.mono fun _ hj=>hj.cluster)
  refine ⟨Y,⟨hcap,hY⟩,w,D,hv,hf,hspan,hli,fun l=>?_⟩
  exact span_staged (F:=F) (N:=fun j:DX => outside ρ (r j.2) S)
    (S:=s ∘ Prod.snd) (W:=v ∘ Prod.snd) (t:=fun j:DX=>j.1+1) (Y:=Y) A ι U
    (hY.mono fun _ hj => hj.2.1) (hspan l)


/-- The strict part is literally spanned by the transformed pre-selection
rows. This remembers more than a rank statement and is what makes the
initial state admissible in an iteration with local conditions. -/
def Starts (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)
    (M:Dial (L.Index d) (L.space d)) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (ι:AA ≃ₐ[cutField χ] Ω (cutField χ)) (F₁ F:cutField χ→+*k₂)
    (s v:ℕ→Γ (cutField χ)→ℕ) (S:Finset ℕ)
    (r:ℕ→ℕ) (u:Ultrafilter ℕ)
    (a:∀j,Address n (height (r j))→L.space d)
    (b:∀j,Γ ℚ→Address n (height (r j)))
    (θ₀:∀j,G₂→Address n (height (r j)))
    {H:ℕ} (e:ℕ) (T:L.space H→+*L.space d)
    {N':Set (DX→cutGroup χ)} {lam':(DX→cutGroup χ)→L.space H}
    {w:World χ DX (L.space H)→ReciprocalSums.EllipticCurves.Evaluation.V O} (hw:w∈envelope U (twin r u) lam' N')
    (W:Submodule O (World χ DX (L.space H)→ReciprocalSums.EllipticCurves.Evaluation.V O)) : Prop :=
  ∃Y:Fin (2^e+1)→DX → ReciprocalSums.CrossPrime.Triad.Radial.Tape (α:cutField χ) (β:cutField χ) (L.raised d),InitialRows A M hα hm hl ι F₁ F s v S r u a b θ₀ e Y ∧
    W≤Submodule.span O (Set.range (fun j=>inflateRow T
      (reading A ι U (twin r u) (fun w=>w.1+1) (Y j)))) ⊔ LinearMap.range (translates hw)

theorem begin_at {H ν:ℕ} (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (M:Dial (L.Index d) (L.space d))
    (hN : N.Prime) (hmod : N%16=7) (hN' : 7<N) (hχ : Cuts (-(N:ℚ)) χ)
    (he : ReciprocalSums.RayClassGroups.Intertwines ι ρ) (hc : Continuous ρ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2) (hr : ∀ j, (r j).Prime)
    (hlong : Tendsto r u atTop) (hd : 0 < d) (hH:d≤H)
    (high:Dial (L.Index H) (L.space H))
    {g:DX→cutGroup χ→L.space H→+ReciprocalSums.CrossPrime.Triad.Geom α β}
    (tr:Tracks (twin r u) (fun j=>j.1+1)
      (fun j x=>ReciprocalSums.DescentCohomology.Radial.phase (L.raised H) (s j.2) (v j.2) (A.pull x.val)) g)
    (loc:G₂→cutGroup χ) (hloc:∀σ,A.pull (loc σ).val=resGal F σ)
    {z:L.space H} (hp:∀ᶠ j in (twin r u:Filter DX),ReciprocalSums.CrossPrime.Triad.Braid.PricedAt (n+1) (j.1+1) z loc
      (fun x:cutGroup χ=>ReciprocalSums.DescentCohomology.Radial.phase (L.raised H) (s j.2) (v j.2) (A.pull x.val)) (g j))
    (h:DX→cutGroup χ) (hy:h*h∈strictSet A (twin r u) F)
    (hh:symbol A high.b (twin r u) (s ∘ Prod.snd) (v ∘ Prod.snd) (h*h)= -1)
    (hcost:H*(2^n*L.test.natDegree)≤ν*(2^n*L.test.natDegree)+imageRank z)
    (hpaid:∀c:ℕ,∀ᶠ E:ℕ in atTop,∀ᶠ j in (u:Filter ℕ),
      ReciprocalSums.CrossPrime.Triad.Braid.Crowd A M hα hm hl ι F₁ F (s j) (v j) (outside ρ (r j) S)
        (a j) (b j) (θ₀ j) γ ζ f (x (height (r j))) Z (E+1)
        (2^(E*(ν*(2^n*L.test.natDegree)+(H-d)*(2^n*L.test.natDegree))+c))) :
    let t:=AdjoinRoot.mk (L.raised H) L.test
    let w:=orientAt U (twin r u) (h*h) (register U (twin r u) (fun j=>j.1+1) g)
    let μ:=symbol A high.b (twin r u) (s ∘ Prod.snd) (v ∘ Prod.snd)
    let D:=2^n*L.test.natDegree
    ∀hw:w∈envelope U (twin r u) μ {h*h}, w≠0 → w∈Killed χ DX (t^d) →
      Module.finrank O (LinearMap.range (translates hw))=d*D →
      ∃W:Submodule O (World χ DX (L.space H)→ReciprocalSums.EllipticCurves.Evaluation.V O),
        Starts U A M hα hm hl ι F₁ F s v S r u a b θ₀ (ν*D+(H-d)*D) (L.fall hH) hw W ∧
        Band U (twin r u) μ {h*h} t d D w W ∧ 2*(H*D)<Module.finrank O W+d*D := by
  intro t w μ D hw hn hk hwidth
  have ht:Tendsto (fun j:DX=>j.1+1) (twin r u:Filter DX) atTop:=
    tendsto_atTop_mono (fun _=>Nat.le_succ _) (twin_first hlong)
  obtain ⟨Y,hY,b₀,R,hb,hR,hspan,hli,hst⟩:=
    pick_rows (U:=U) A M hN hmod hN' hχ he hc hS hr hlong hd hpaid
  have hm':ν*D+(H-d)*D<Fintype.card (Fin b₀):=by rw [Fintype.card_fin];exact hb
  have hpair:=balance_entry (s:=s ∘ Prod.snd) (v:=v ∘ Prod.snd)
    L hH tr ht high.b M.b loc hloc hp hα hm hl h hy hh hk R hli hR hst hw hn hwidth hcost hm'
  refine ⟨whole hw (fun j=>inflateRow (L.fall hH) (R j)),⟨Y,hY,?_⟩,hpair⟩
  exact sup_le_sup (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (fun j=>inflate_span (L.fall hH) (hspan j)))) le_rfl

end ReciprocalSums.CrossPrime.Triad.Shore
end


/-! One actual anti-character acting on every strict row at once.
Only the coordinates seen by the ultrafilter are retained; the zero
character is used at the (irrelevant) exceptional indices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.TateModule ReciprocalSums.Shear Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Moving ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "Dy" => ReciprocalSums.OnePlace.Dyadic
variable {I J : Type} [Fintype J] {u : Ultrafilter I}
    {χ : Quad ℚ} {S : Finset ℕ} {θ : cutGroup χ →* Dy}
    {r : I → ℕ} {η : ∀ i, cutGroup χ →* Digit (height (r i))}
    {n d : ℕ} {p : ArithmeticFiber n} {L : Lens p}
    {ρ : Γ (cutField χ) →* (cutField χ).fixingSubgroup}
    {s v : I → Γ (cutField χ) → ℕ}
open IsLocalRing ReciprocalSums.EllipticCurves.Tower.Binary.Duo
variable {α β:ℚ} {τ:Γ ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)}
  {C:Type} [CommRing C] [IsLocalRing C]

/-- A definite offending state, with the full detector quantifiers.
This is not a claim about the existence of an arithmetic successor. -/
def Challenge {χ:Quad ℚ} {I R:Type} [CommRing R] [Algebra O R]
    (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (u:Ultrafilter I) (lam0:(I→cutGroup χ)→R)
    (N:Set (I→cutGroup χ)) (t:R) (k₀ d:ℕ) (τ:Γ ℚ) (p:ℕ)
    (lawfulRows : ℕ→LineRecord χ I R→Submodule O (LineRecord χ I R)→Prop) : Prop :=
    ∃ (r:ℕ) (w:LineRecord χ I R) (Y:Submodule O (LineRecord χ I R)),
      r≤k₀ ∧ ∃ hY:Band U u lam0 N t r d w Y, lawfulRows r w Y ∧
      2*(k₀*d)<Module.finrank O Y+r*d ∧
      ∀ ν : I → ℕ, Tendsto ν (u:Filter I) atTop → ∀ b : I → ℕ,
      ∃ (l : I → ℕ) (γ : I → Γ ℚ),
        (∀ i, ReciprocalSums.CrossPrime.Triad.Auxiliary U χ τ p (ν i) (b i) (l i) (γ i)) ∧
        (∀ i, ∀ x : ReciprocalSums.CrossPrime.Triad.Geom α β, (2^(ν i):ℕ) • x=0 → G5.CTSk.act (stable α β) (γ i ^ 2) x=x) ∧
        (∀ c:R, ReciprocalSums.DescentCohomology.Shore.readAt (atSquare χ γ) (translates (hY.inside hY.line) c)=0 →
            translates (hY.inside hY.line) c=0) ∧
        r*d < Module.finrank O (Y.map (ReciprocalSums.DescentCohomology.Shore.readAt (atSquare χ γ))) ∧
        ∀ s w' Z, s≤k₀ → Band U u lam0 N t s d w' Z → lawfulRows s w' Z →
          ∀ σ:I→cutGroup χ,
          Y ⊓ LinearMap.ker (ReciprocalSums.DescentCohomology.Shore.readAt (atSquare χ γ)) ≤ Z ⊓ LinearMap.ker (ReciprocalSums.DescentCohomology.Shore.readAt σ) →
          r*d≤Module.finrank O (Z.map (ReciprocalSums.DescentCohomology.Shore.readAt σ)) →
          s*d<Module.finrank O (Y.map (ReciprocalSums.DescentCohomology.Shore.readAt (atSquare χ γ)))

theorem final_challenge (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)
    (M:Dial J (L.space d)) (w:Oˣ) (hp:Prime p) (hd:0<d)
    {D:ℕ} (hD:Fintype.card J=d*D)
    (E:ReciprocalSums.CrossPrime.Triad.RealBase α β U χ τ) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    {N:ℕ} (hN:0<N) (hχ:Cuts (-(N:ℚ)) χ)
    (π:ArithmeticFiber n →+* ResidueField C) (hπ:π p=0)
    (hθ:Visible (cutGroup χ) S θ)
    (hn:2≤n) (hr:Tendsto (fun j=>height (r j)) (u:Filter I) atTop)
    (h : ∀ᶠ i in (u : Filter I), ¬2 ∣ r i ∧ (∃ y, Signed (r i) y (η i)) ∧
      ∀ g ∈ cutGroup χ, L.unbeam w d (height (r i)) (roll θ (r i) (η i) w n g) =
        ReciprocalSums.DescentCohomology.Radial.phase (L.raised d) (s i) (v i) (A.pull g))
    (h₀:I→cutGroup χ) (hz:symbol A M.b u s v (h₀*h₀)= -1)
    (lawful:ℕ→LineRecord χ I (L.space d)→Submodule O (LineRecord χ I (L.space d))→Prop)
    {r₀:ℕ} (hr₀:r₀≤d)
    (hstart:Winning U u (symbol A M.b u s v) {h₀*h₀}
      (AdjoinRoot.mk (L.raised d) L.test) d D lawful r₀) :
    Challenge U u (symbol A M.b u s v) {h₀*h₀}
      (AdjoinRoot.mk (L.raised d) L.test) d D τ N lawful := by
  letI : Algebra O (ResidueField C) := (coeffTo π).toAlgebra
  letI : Module.Finite O (L.space d) := Module.Finite.of_basis M.b
  obtain ⟨q,hQ,hq⟩ := L.same_character hp hd π hπ
  let φ := refract M.b w u hd hr q
  have hsym : ∀ y, q (symbol A M.b u s v y) = weight (frame θ r η) φ y :=
    as_symbol A M.b w hd hr (h.mono fun _ hj=>hj.2) q
  have hroot : ∃ y, weight (frame θ r η) φ y = ζAt π ^ (2^(0:ℕ)) := by
    obtain ⟨y,hy⟩ := frame_root M.b w hd hr hθ (h.mono fun _ hj=>⟨hj.1,hj.2.1⟩)
    refine ⟨y,?_⟩
    rw [pow_zero,pow_one]
    change q (shade M.b w u hd hr (fun j=>frame θ r η (y j))) = _
    rw [hy]
    change q (AdjoinRoot.mk (L.raised d) (Polynomial.C (character O n))) = _
    rw [hq,Polynomial.coe_C]
    rfl
  have hτ : τ ∉ cutGroup χ := by
    intro hmem
    change χ τ = 1 at hmem
    rw [E.outside] at hmem
    exact absurd hmem (by decide)
  exact switch_obstruction M hD E hα hm hl hN hχ π φ (frame_cont hθ) (frame_anti hθ hτ)
    (e₀:=0) hn hroot q hQ hsym (actual_clock L hp (coeffTo_injective π) q)
    ⟨h₀,Set.mem_singleton _,hz⟩ lawful hr₀ hstart

end ReciprocalSums.CrossPrime.Triad.Shore
end
