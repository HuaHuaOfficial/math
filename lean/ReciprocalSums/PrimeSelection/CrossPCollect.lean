import ReciprocalSums.PrimeSelection.CrossPMount
import ReciprocalSums.DescentConditions.CrossDTake
import ReciprocalSums.ModularForms.CrossHSheet
import ReciprocalSums.LevelStructures.CrossKBalance

/-! Collect genuine signed strips on the same adjusted cut and the same
family of representatives. Finite order kills the central entry directly. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]

theorem collected {N:ℕ} {α β δ:ℚ} {J:Model} [NeZero N]
    (sm:RadicalFrame α β) (M₀:Packet α β)
    (hN:1<N) (h4:4∣N) (support:Series.Supports (E α β) N)
    (F:ComplexFrame α β) (hd:δ≠0) (hδ:‖(δ:k₂)‖≤1) (hm:F.Match J N 0 δ) :
    ∃ B:ℕ,∀{W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
      {p q d:ℕ} [Fact p.Prime] [Fact q.Prime] {X:WithEis W p N q}
      {π₀:(𝓞 W)→+*ZMod N} {χ:Quad ℚ}
      {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
      {z:ClassGroup (𝓞 W)→O} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
      {u:Oˣ} {D:∀n,Fibre X.S.e X.o n}
      (_:B<p) {T₀:ℕ} (_:CutData α β T₀ p χ) (_:IsSquare (algebraMap ℚ k₂ (-(p:ℚ))))
      (_:Reverse X.o X.πN π₀) (_:p%8=7) (_:Cuts (-(p:ℚ)) χ)
      (_:∀x,σ (X.o.i x)=incl (X.S.e x)) (_:Ray.Calibrated (σ.comp ιc) δ G)
      (_:Fans X.πN) (_:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
      (_:Odd (Fintype.card (ClassGroup (𝓞 W)))) (_:Continuous θ)
      (_:Ray.Mounted θ d X J ιc z G u D)
      {b₀:Γ ℚ} (_:emb b₀=σ.comp ιc) {g₀:Γ k₂} {v:ℕ→Unram.L}
      {Z:Points (α:K₂) (β:K₂)→+K₂} (_:cyclo 2 g₀) (_:Compatible g₀ v) (_:NormalLog (α:=α) (β:=β) Z)
      {U:Filter ℕ} {r:ℕ→ℕ} [∀i,Fact (r i).Prime] {γ:ℕ→cutGroup χ},
      Tendsto r U atTop → (∀ n,∀ᶠ i in U,r i≡1 [MOD (2^n)]) →
      (∀ᶠ i in U,AbsoluteFrob (r i) (γ i).val) →
      (∀ᶠ i in U,shave 3 (θ (γ i))=Multiplicative.ofAdd 4) →
      let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
      ∃hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ,
        IsOfFinAddOrder (oldTrace π₀ X.o X.R (Triad.read ιc J α β)) ∧
        ∀ᶠ n:ℕ in atTop, ∀ j t:ℕ, admissible N (n+1+2)→∀ᶠ i in U,
        Nonempty (Split (𝓞 W) (r i)) ∧
        ∃R':Reps (𝓞 W) N (r i), R'.rep=X.R.rep ∧
          ∀(P:Split (𝓞 W) (r i)) {h:ℕ},2^h∣r i-1→∀{x:cutGroup χ}{ψ:cutGroup χ→*Digit h},
            TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) (r i)) x → ReciprocalSums.RayClassGroups.Signed (r i) x ψ →
            ∃(L:(ZMod (r i))ˣ→*Digit h) (a:ClassGroup (𝓞 W)→ZMod (2^h)),
            Angle.Table X.o X.πN π₀ ιc X.S.e R' P (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' J 1 z b L a ψ ∧
            (∀v:Digit h, ∃y:cutGroup χ,b y=1 ∧ ψ y=v) ∧
            Angle.At (sm.pos.trans sm.lt).ne' sm.pos.ne' X.o π₀ ιc R' P sm.lt.ne' J 1 j L a ψ 0 ∧
            (centralProduct (bare0 X.o π₀ ιc J R' P L a G) 0 = 0) ∧
            ∃ (c:ReciprocalSums.DescentCohomology.Ink.I h→O) (F:Sheet O), Taken α β δ hs b₀ g₀ v Z (n+1) t d X π₀ ιc J R' P L a ψ u z G D c F := by
  obtain ⟨B,hB⟩:=signed_sheet F (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne'
    hN h4 support M₀ hd hδ hm
  refine ⟨B,?_⟩
  intro W _ _ _ p q d _ _ X π₀ χ σ ιc G z θ u D hl T₀ hcomp hsq hπ ho hχ hσ hc
    hfan hunit hodd hθ H b₀ hplace g₀ v Z hg₀ hv hZ U r _ γ hr hmod hf hbit
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  obtain ⟨hb,hG⟩:=H.clock hθ
  obtain ⟨hQ,_,hrow⟩:=hB (γ:=fun i=>(γ i).val) hl hcomp hsq X.o X.S hπ ho hχ hσ hc
    X.R 1 hfan hunit hodd H.1 hb hG hr hmod hf
    (Eventually.of_forall fun i=>(γ i).property)
  have hs:=ReciprocalSums.DescentCohomology.LocalTwo.of_cut hχ hsq
  obtain ⟨v',hv'⟩:=Generator.corrected hg₀ hv
  have hzero : G (oldTrace π₀ X.o X.R (Triad.read ιc J α β)) = 0 := by
    obtain ⟨k,hk,hkQ⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hQ
    have hx := congrArg G hkQ
    rw [map_nsmul,map_zero,nsmul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr hk.ne')
  refine ⟨hs,hQ,?_⟩
  filter_upwards [H.2.2] with n hn
  obtain ⟨ht,B',hB'⟩:=hn
  intro j t hOK
  filter_upwards [hrow j (n+1) t (Nat.succ_pos _) hOK D,
    hr.eventually (eventually_gt_atTop (2+Series.cover α β)),hf,hbit] with i hi hi' hf' hbit'
  obtain ⟨_,hp',R',hR,hh⟩:=hi
  refine ⟨hp',R',hR,?_⟩
  intro P h hh' x ψ hx hsigned
  obtain ⟨L,a,T,Hf,joint,atq,center,mix⟩:=hh P hh' hx hsigned
  refine ⟨L,a,T,joint,atq,?_,?_⟩
  · simpa only [hzero,mul_zero,zero_pow (by decide : 2≠0)] using center
  have odd:=Nat.Prime.odd_of_ne_two (Fact.out:(r i).Prime) (by omega)
  have hc₀:Ray.Calibrated (emb b₀) δ G := by rwa [hplace]
  have hbit₀:(b (γ i)).toAdd=u.val*(θ (γ i)).toAdd:=rfl
  exact take_sheet (X:=X) (vp:=γ i) (θ:=θ) sm M₀ hs T odd hsigned hg₀ hv hv' hZ hd hc₀ Hf
    le_rfl (Nat.le_add_right _ _) ht hbit' (Ray.even_point (r:=r i) (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' (by omega) (by omega)) hbit₀ hB'
    (mix (n+1) le_rfl (Nat.le_add_right _ _))

end Pulse
end ReciprocalSums.CrossPrime.Triad
