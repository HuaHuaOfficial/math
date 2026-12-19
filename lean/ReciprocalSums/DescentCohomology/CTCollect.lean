import ReciprocalSums.DescentCohomology.CTMount
import ReciprocalSums.DescentCohomology.CTTake

/-!
# Same-sample joint rows

The split prime and its local Galois row are those of the input sequence.
The height cutoff is independent of the Kummer depth and the width of the
finite strip.  Both the marked residual displacement and the true ordinary
coefficient sheet are certified on the same auxiliary ray and representatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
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


theorem collected {K N:ℕ} {m δ ε:ℚ} {J:Model} [NeZero N]
    (sm:Sample K ε m) (hN:1<N) (h4:4∣N) (support:QSeries.supports m N)
    {Λ:PeriodPair} {α β:ℂ} (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark Λ α β)
    (he:WP.lam Λ α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:k₂)‖≤1)
    (hm:Match E J m δ N) :
    ∃ B:ℕ,∀{W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
      {p q d:ℕ} [Fact p.Prime] [Fact q.Prime] {X:WithEis W p N q}
      {π₀:(𝓞 W)→+*ZMod N} {χ:Quad ℚ}
      {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
      {z:ClassGroup (𝓞 W)→O} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
      {u:Oˣ} {D:∀n,Fibre X.S.e X.o n}
      (_:B<p) (_:ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p) {τ₀:Γ ℚ} (_:χ τ₀≠1)
      (_:Reverse X.o X.πN π₀) (_:p%8=7) (_:Cuts (-(p:ℚ)) χ)
      (_:∀x,σ (X.o.i x)=incl (X.S.e x)) (_:Ray.Calibrated (σ.comp ιc) δ G)
      (_:Fans X.πN) (_:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
      (_:Odd (Fintype.card (ClassGroup (𝓞 W)))) (_:Continuous θ)
      (_:Ray.Mounted θ d X J ιc z G u D)
      {b₀:Γ ℚ} (_:emb b₀=σ.comp ιc) {g₀:Γ k₂} {v:ℕ→Unram.L}
      {Z:Points (m:K₂)→+K₂} (_:cyclo 2 g₀) (_:Compatible g₀ v) (_:NormalLog (m:=m) Z)
      {U:Filter ℕ} {r:ℕ→ℕ} [∀i,Fact (r i).Prime] {γ:ℕ→cutGroup χ} {τ:Γ ℚ},
      Tendsto r U atTop → (∀ n,∀ᶠ i in U,r i≡1 [MOD (2^n)]) →
      (∀ᶠ i in U,AbsoluteFrob (r i) (γ i).val) →
      Tendsto (fun i=>J_matrix sm (γ i).val) U (𝓝 (J_matrix sm τ)) →
      (J_matrix sm τ).det=1 → (∀ᶠ i in U,shave 3 (θ (γ i))=Multiplicative.ofAdd 4) →
      let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
      ∃(hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ) (Q:Points m) (g:Tate ((ordinary m).HSel χ)),
        ReciprocalSums.Selmer.base m Q=oldTrace π₀ X.o X.R (read ιc J m) ∧
        (ordinary m).HKummer χ (ReciprocalSums.Selmer.base m Q) g ∧
        ∀ᶠ n:ℕ in atTop, ∀ j t:ℕ, admissible N (n+1+2)→∀ᶠ i in U,
        Nonempty (Split (𝓞 W) (r i)) ∧
        ∃R':Reps (𝓞 W) N (r i), R'.rep=X.R.rep ∧
          ∀(P:Split (𝓞 W) (r i)) {h:ℕ},2^h∣r i-1→∀{x:cutGroup χ}{ψ:cutGroup χ→*Digit h},
            TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) (r i)) x → ReciprocalSums.RayClassGroups.Signed (r i) x ψ →
            ∃(L:(ZMod (r i))ˣ→*Digit h) (a:ClassGroup (𝓞 W)→ZMod (2^h)),
            Angle.Table X.o X.πN π₀ ιc X.S.e R' P sm.gates.1.ne' sm.gates.2.1.ne J 1 z b L a ψ ∧
            (∀v:Digit h, ∃y:cutGroup χ,b y=1 ∧ ψ y=v) ∧
            Angle.At sm.gates.1.ne' X.o π₀ ιc R' P sm.gates.2.1.ne J 1 j L a ψ
              ((((1:O)*((J_matrix sm τ).trace-2)) • g)
                (dyadicModuleEquiv (denominator j))) ∧
            (centralProduct (bare0 X.o π₀ ιc J R' P L a G) 0 =
              (((pointTrace m (r i)-2:ℤ):K₂)*G (oldTrace π₀ X.o X.R (read ιc J m)))^2) ∧
            ∃ (c:I h→O) (F:Sheet O), Taken m δ hs b₀ g₀ v Z (n+1) t d X π₀ ιc J R' P L a ψ u z G D c F := by
  obtain ⟨B,hB⟩:=signed_sheet sm hN h4 support E he hd hδ hm
  refine ⟨B,?_⟩
  intro W _ _ _ p q d _ _ X π₀ χ σ ιc G z θ u D hl hcomp τ₀ hτ hπ ho hχ hσ hc
    hfan hunit hodd hθ H b₀ hplace g₀ v Z hg₀ hv hZ U r _ γ τ hr hmod hf hJ hdet hbit
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  obtain ⟨hb,hG⟩:=H.clock hθ
  obtain ⟨Q,g,hQ,hg,hrow⟩:=hB (γ:=fun i=>(γ i).val) hl hcomp hτ X.o X.S hπ ho hχ hσ hc
    X.R 1 hfan hunit hodd H.1 hb hG hr hmod hf hJ hdet
    (Eventually.of_forall fun i=>(γ i).property)
  have hsq:IsSquare (algebraMap ℚ k₂ (-(p:ℚ))) :=
    by simpa only [map_neg,map_natCast] using (hcomp.2.2.2.2.2.2 2 hcomp.1.symm).resolve_right (fun e=>e.1 rfl)
  have hs:=ReciprocalSums.DescentCohomology.LocalTwo.of_cut hχ hsq
  obtain ⟨v',hv'⟩:=Generator.corrected hg₀ hv
  obtain ⟨C,hC⟩:=Ray.even_point sm
  refine ⟨hs,Q,g,hQ,hg,?_⟩
  filter_upwards [H.2.2] with n hn
  obtain ⟨ht,B',hB'⟩:=hn
  intro j t hOK
  filter_upwards [hrow j (n+1) t (Nat.succ_pos _) hOK D,
    hr.eventually (eventually_gt_atTop (2+C)),hf,hbit] with i hi hi' hf' hbit'
  obtain ⟨_,hp',R',hR,hh⟩:=hi
  refine ⟨hp',R',hR,?_⟩
  intro P h hh' x ψ hx hsigned
  obtain ⟨L,a,T,Hf,joint,atq,center,mix⟩:=hh P hh' hx hsigned
  refine ⟨L,a,T,joint,atq,center,?_⟩
  have odd:=Nat.Prime.odd_of_ne_two (Fact.out:(r i).Prime) (by omega)
  have hc₀:Ray.Calibrated (emb b₀) δ G := by rwa [hplace]
  have hbit₀:(b (γ i)).toAdd=u.val*(θ (γ i)).toAdd:=rfl
  exact take_sheet (X:=X) (vp:=γ i) (θ:=θ) sm hs T odd hsigned hg₀ hv hv' hZ hd hc₀ Hf
    le_rfl (Nat.le_add_right _ _) ht hbit' (hC _ (by omega) (γ i).val hf') hbit₀ hB'
    (mix (n+1) le_rfl (Nat.le_add_right _ _))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
