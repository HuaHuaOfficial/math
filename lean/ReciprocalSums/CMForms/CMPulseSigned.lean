import ReciprocalSums.CMForms.CMPulseNativeAll
import ReciprocalSums.CMForms.CMPulseRows
import ReciprocalSums.Descent.SplitPrimes.Signed

/-! The same auxiliary rows carry both the prescribed
Kummer specialization at every fixed denominator and the genuine
finite integral Fourier table, with the old Euler factor before
changing coordinates in the anticyclotomic variable. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

theorem signed_sheet {K N:ℕ} {m δ ε:ℚ} {J:Model} [NeZero N]
    (sm:Sample K ε m) (hN:1<N) (h4:4∣N) (support:QSeries.supports m N)
    {Λ:PeriodPair} {α β:ℂ} (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark Λ α β)
    (he:WP.lam Λ α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (hm:Match E J m δ N) :
    ∃ B:ℕ,∀{W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
      {p q:ℕ} [Fact p.Prime] {f:Form p N} {π π₀:(𝓞 W)→+*ZMod N} {χ:Quad ℚ}
      {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
      {z:ClassGroup (𝓞 W)→ℤ_[2]} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
      (_:B<p) (_:ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p) {τ₀:Γ ℚ} (_:χ τ₀≠1)
      (o:Oriented (𝓞 W) f) (S:DyadicAt p π),
      Reverse o π π₀ → p%8=7 → Cuts (-(p:ℚ)) χ →
      (∀x,σ (o.i x)=incl (S.e x)) → Ray.Calibrated (σ.comp ιc) δ G →
      ∀(R:Reps (𝓞 W) N q) (w:ℤ), Fans π →
      (∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1) → Odd (Fintype.card (ClassGroup (𝓞 W))) →
      Labels (e:=S.e) (o:=o) R z → Continuous b →
      (∀g,Ray.Law ιc o S.e π R z g (b g).toAdd) →
      ∀{I:Type} {U:Filter I} {r:I→ℕ} [∀i,Fact (r i).Prime] {γ:I→Γ ℚ} {τ:Γ ℚ},
      Tendsto r U atTop → (∀ n,∀ᶠ i in U,r i≡1 [MOD (2^n)]) →
      (∀ᶠ i in U,AbsoluteFrob (r i) (γ i)) →
      Tendsto (fun i=>J_matrix sm (γ i)) U (𝓝 (J_matrix sm τ)) →
      (J_matrix sm τ).det=1 → (∀ᶠ i in U,χ (γ i)=1) →
      ∃(Q:Points m) (g:Tate ((ordinary m).HSel χ)),
        ReciprocalSums.Selmer.base m Q=oldTrace π₀ o R (read ιc J m) ∧
        (ordinary m).HKummer χ (ReciprocalSums.Selmer.base m Q) g ∧
        ∀j s t:ℕ,0<s→admissible N (s+2)→∀D:(∀n,Fibre S.e o n),∀ᶠ i in U,
        ∃hc:χ (γ i)=1, Nonempty (Split (𝓞 W) (r i)) ∧
        ∃R':Reps (𝓞 W) N (r i), R'.rep=R.rep ∧
          ∀(P:Split (𝓞 W) (r i)) {h:ℕ},2^h∣r i-1→∀{x:cutGroup χ}{ψ:cutGroup χ→*Digit h},
            TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) (r i)) x → ReciprocalSums.RayClassGroups.Signed (r i) x ψ →
            ∃(L:(ZMod (r i))ˣ→*Digit h) (a:ClassGroup (𝓞 W)→ZMod (2^h)),
            Angle.Table o π π₀ ιc S.e R' P sm.gates.1.ne' sm.gates.2.1.ne J w z b L a ψ ∧
            FiniteSheet s (s+t) h (centralProduct (bare0 o π₀ ιc J R' P L a G))
              (mixedProduct (fun n=>bare o π ιc J R' P L a z G (D n))) ∧
            (∀v:Digit h, ∃y:cutGroup χ,b y=1 ∧ ψ y=v) ∧
            Angle.At sm.gates.1.ne' o π₀ ιc R' P sm.gates.2.1.ne J w j L a ψ
              ((((w:ℤ_[2])*((J_matrix sm τ).trace-2)) • g)
                (dyadicModuleEquiv (denominator j))) ∧
            (centralProduct (bare0 o π₀ ιc J R' P L a G) 0 =
              (((pointTrace m (r i)-2:ℤ):K₂)*G (oldTrace π₀ o R (read ιc J m)))^2) ∧
            ∀ n, s ≤ n → n ≤ s+t → ∀{θ:Test n}{ζ:AddChar (Tate.R n) K₂},θ.IsPrimitive→ζ.IsPrimitive→
              mixedProduct (fun e=>bare o π ιc J R' P L a z G (D e)) n θ 0 =
                (2:K₂)^(n+2)*(Ray.factor (pointTrace m (r i)) (θ (red n (b ⟨γ i,hc⟩).toAdd))^2 *
                  Ray.paired θ ζ z G (read ιc J m ∘ (D n).genuine π R)):=by
  have hb:=allow_zero N
  have hp:=(param_at_infty E he hN hb hd hm).1
  obtain ⟨B,hB⟩:=native_strip sm hN h4 support E he hd hδ hm hp
  obtain ⟨C,hC⟩:=Hilbert.clean_at_all J hN (hm.mono (fun _ h=>h.1))
  refine ⟨max B C,?_⟩
  intro W _ _ _ p q _ f π π₀ χ σ ιc G z b hl hcomp τ₀ hτ o S hπ ho hχ hσ hc
    R w hfan hunit hodd hz hb' hG I U r _ γ τ hu hr hf hg hdet hcut
  have hd':2∣N:=dvd_trans (by decide:2∣4) h4
  have hs:Hilbert.ClearAt J N p:=hC p (by omega) (Fact.out:p.Prime)
  have hsq:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))) :=
    by simpa only [map_neg,map_natCast] using (hcomp.2.2.2.2.2.2 2 hcomp.1.symm).resolve_right (fun e=>e.1 rfl)
  obtain ⟨Q,g,hQ,hg',he'⟩:=Angle.signed_rows sm hcomp hτ o S hπ ho hχ hp hs
    ιc hb R w hd' hunit hodd hz hb' hG hu hr hf hg hdet hcut
  refine ⟨Q,g,hQ,hg',?_⟩
  intro j s t hs' hsN D
  obtain ⟨K',hK'⟩:=common_augment S (hπ.marker S) R ho hd' hfan hunit hodd ιc hz hG hχ
    sm.gates.1.ne' sm.gates.2.1.ne hp hs hb D G s (s+t) hs'
  filter_upwards [he' j,hcut,hf,hu.eventually (eventually_gt_atTop K')] with i hi hci hfi hr'
  obtain ⟨hp',R',hR,hrow⟩:=hi
  obtain ⟨h₂,hcop,_,ha⟩:=hK' (r i) hr' ⟨γ i,hci⟩ hfi
  refine ⟨hci,hp',R',hR,?_⟩
  intro P h hh x ψ htest hsigned
  obtain ⟨L,a,T,hton,hat⟩:=hrow P hh htest hsigned
  have hr₁:=Nat.Prime.odd_of_ne_two (Fact.out:(r i).Prime) h₂.ne'
  have hsh:=hB o S (by omega) ho hχ hsq hσ hc hπ hodd hunit hr₁ hcop hR hz hG
    T D s t hs' hsN
  obtain ⟨C',hz₀,hf₀,hy,hf₁⟩:=ha P R' hR L a hsh
  refine ⟨L,a,T,hsh,hton,hat,(hz₀ 0).symm.trans hf₀,?_⟩
  intro n hn hn' θ ζ hθ hζ
  have hx:=hy n hn hn' θ 0 hθ
  rw [inverse_trivial,hf₁ n hn hn' hθ hζ] at hx
  rw [mixedProduct,inverse_trivial]
  exact hx.symm

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
