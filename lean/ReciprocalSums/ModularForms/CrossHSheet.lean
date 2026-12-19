import ReciprocalSums.ModularForms.CrossHRetag
import ReciprocalSums.ModularForms.CrossHAugment
import ReciprocalSums.ModularForms.CrossHInfinity
import ReciprocalSums.Cohomology.CrossMFinite
import ReciprocalSums.PrimeSelection.CrossPNative

/-! Signed sheets at a single split prime preserve both the actual Fourier
amplitude and the zero central Kummer class.  The old point is only
required to be torsion over the quadratic cut. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open ReciprocalSums.Selmer (Quad Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open CM.AxisPair.Pulse (Test transform inverse_trivial centralProduct mixedProduct FiniteSheet)
open CM.QSeries (Allow allow_zero)
open CM.AxisPair (Fans)
open CM.AxisPair.Facing (Reverse)
open CM.QSeries.Quay (admissible)
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.OnePlace (Digit TestAt)
open Filter
open scoped Topology ReciprocalSums.EllipticCurves.Center.System
namespace Pulse
local notation "K₂" => ℂ_[2]

theorem signed_sheet {N:ℕ} {α β δ:ℚ} {J:Model} [NeZero N]
    (F:ComplexFrame α β) (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (hN:1<N) (h4:4∣N) (support:Series.Supports (E α β) N) (pk:Packet α β)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (hM:F.Match J N 0 δ) :
    ∃ B:ℕ,∀{W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
      {p q:ℕ} [Fact p.Prime] {f:Form p N} {π π₀:(𝓞 W)→+*ZMod N} {χ:Quad ℚ}
      {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
      {z:ClassGroup (𝓞 W)→ℤ_[2]} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
      (_:B<p) {T₀:ℕ} (_:CutData α β T₀ p χ) (_:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
      (o:Oriented (𝓞 W) f) (S:DyadicAt p π),
      Reverse o π π₀ → p%8=7 → Cuts (-(p:ℚ)) χ →
      (∀x,σ (o.i x)=incl (S.e x)) → Ray.Calibrated (σ.comp ιc) δ G →
      ∀(R:Reps (𝓞 W) N q) (w:ℤ), Fans π →
      (∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1) → Odd (Fintype.card (ClassGroup (𝓞 W))) →
      Labels (e:=S.e) (o:=o) R z → Continuous b →
      (∀g,CM.AxisPair.Ray.Law ιc o S.e π R z g (b g).toAdd) →
      ∀{I:Type} {U:Filter I} {r:I→ℕ} [∀i,Fact (r i).Prime] {γ:I→Γ ℚ},
      Tendsto r U atTop → (∀ n,∀ᶠ i in U,r i≡1 [MOD (2^n)]) →
      (∀ᶠ i in U,AbsoluteFrob (r i) (γ i)) →
      (∀ᶠ i in U,χ (γ i)=1) →
      let Q:=oldTrace π₀ o R (Triad.read ιc J α β)
      IsOfFinAddOrder Q ∧ (diagram α β).HKummer χ Q 0 ∧
        ∀j s t:ℕ,0<s→admissible N (s+2)→∀D:(∀n,Fibre S.e o n),∀ᶠ i in U,
        ∃hc:χ (γ i)=1, Nonempty (Split (𝓞 W) (r i)) ∧
        ∃R':Reps (𝓞 W) N (r i), R'.rep=R.rep ∧
          ∀(P:Split (𝓞 W) (r i)) {h:ℕ},2^h∣r i-1→∀{x:cutGroup χ}{ψ:cutGroup χ→*Digit h},
            TestAt (ReciprocalSums.RayClassGroups.relations (cutGroup χ) (r i)) x → ReciprocalSums.RayClassGroups.Signed (r i) x ψ →
            ∃(L:(ZMod (r i))ˣ→*Digit h) (a:ClassGroup (𝓞 W)→ZMod (2^h)),
            Angle.Table o π π₀ ιc S.e R' P hα hβ hab J w z b L a ψ ∧
            FiniteSheet s (s+t) h (centralProduct (bare0 o π₀ ιc J R' P L a G))
              (mixedProduct (fun n=>bare o π ιc J R' P L a z G (D n))) ∧
            (∀v:Digit h, ∃y:cutGroup χ,b y=1 ∧ ψ y=v) ∧
            Angle.At hα hβ o π₀ ιc R' P hab J w j L a ψ
              0 ∧
            (centralProduct (bare0 o π₀ ιc J R' P L a G) 0 =
              (((Series.pointTrace (E α β) (r i)-2:ℤ):K₂)*G (oldTrace π₀ o R (Triad.read ιc J α β)))^2) ∧
            ∀ n, s ≤ n → n ≤ s+t → ∀{θ:Test n}{ζ:AddChar (CM.Tate.R n) K₂},θ.IsPrimitive→ζ.IsPrimitive→
              mixedProduct (fun e=>bare o π ιc J R' P L a z G (D e)) n θ 0 =
                (2:K₂)^(n+2)*(CM.AxisPair.Ray.factor (Series.pointTrace (E α β) (r i)) (θ (red n (b ⟨γ i,hc⟩).toAdd))^2 *
                  Ray.paired θ ζ z G (Triad.read ιc J α β ∘ (D n).genuine π R)) := by
  have hb:=allow_zero N
  obtain ⟨hp,havoid⟩:=F.param_at_infty hN hb hd hM
  obtain ⟨B,hB⟩:=native_strip F hα hβ hab hN h4 support pk hd hδ hM hp
  obtain ⟨C,hC⟩:=CM.AxisPair.Hilbert.clean_at_all J hN havoid
  refine ⟨max B C,?_⟩
  intro W _ _ _ p q _ f π π₀ χ σ ιc G z b hl T₀ hcut hsq o S hπ ho hχ hσ hc
    R w hfan hunit hodd hz hb' hG I U r _ γ hu hr hf hgood
  have hd':2∣N:=dvd_trans (by decide:2∣4) h4
  have hs:CM.AxisPair.Hilbert.ClearAt J N p:=hC p (by omega) (Fact.out:p.Prime)
  have hK:=Angle.old_zero hcut o (hπ.marker S) ho hχ ιc R J
  have htor:=fixed_torsion hα hβ hab hχ (Hilbert.fixed o (hπ.marker S) ho hχ ιc R J α β) hK
  have he':=Angle.signed_rows hcut hα hβ hab o S hπ ho hχ hp hs
    ιc hb R w hd' hunit hodd hz hb' hG hu hf hgood
  refine ⟨htor,hK,?_⟩
  intro j s t hs' hsN D
  obtain ⟨K',hK'⟩:=CM.AxisPair.Pulse.old_rows S R ho hd' hfan hunit hodd ιc hz hG hχ D (s+t)
  filter_upwards [he' j,hgood,hf,hu.eventually (eventually_gt_atTop K')] with i hi hci hfi hr'
  obtain ⟨hp',R',hR,hrow⟩:=hi
  obtain ⟨h₂,hcop,_,ha⟩:=hK' (r i) hr' ⟨γ i,hci⟩ hfi
  refine ⟨hci,hp',R',hR,?_⟩
  intro P h hh x ψ htest hsigned
  obtain ⟨L,a,T,hton,hat⟩:=hrow P hh htest hsigned
  have hr₁:=Nat.Prime.odd_of_ne_two (Fact.out:(r i).Prime) h₂.ne'
  have hsh:=hB o S (by omega) ho hχ hsq hσ hc hπ hodd hunit hr₁ hcop hR hz hG
    T D s t hs' hsN
  refine ⟨L,a,T,hsh,hton,hat,?_,?_⟩
  · rw [tame_ground_pair o (hπ.marker S) ho hχ hα hβ hab hp hs ιc hb hcop]
    unfold oldTrace CM.base
    rw [hR]
  intro n hn hn' θ ζ hθ hζ
  have hn₀:=lt_of_lt_of_le hs' hn
  obtain ⟨T'⟩:=ha P R' hR n hn₀ hn'
  rw [mixedProduct,inverse_trivial]
  have hpair:=tame_pair (L:=L) (a:=a) ho hχ hα hβ hab hp hs ιc hb hcop hd' h₂ T' G hn₀ hθ hζ
  rw [CM.AxisPair.Pulse.duplicate (D n) hR] at hpair
  exact hpair

end Pulse
end ReciprocalSums.CrossPrime.Triad
