import ReciprocalSums.GaloisActions.CrossGPort
import ReciprocalSums.GaloisActions.CrossGCharter
import ReciprocalSums.DescentConditions.CrossDFrame
import ReciprocalSums.DescentCohomology.CTFrobField

/-! Fix the lower bound before the prime is chosen. The same
realized gauges, not a second sequence, supply every signed strip. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.OnePlace
open Filter ReciprocalSums.QuadraticOrders NumberField ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open scoped Classical Topology nonZeroDivisors
namespace Stage

theorem land {N:ℕ} [NeZero N] {α β δ:ℚ} {J:Model}
    (s:RadicalFrame α β) (P:Packet α β)
    (hN:1<N) (hdiv:4∣N) (support:Series.Supports (E α β) N)
    (F:ComplexFrame α β) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (hm:F.Match J N 0 δ) :
    ∃ B:ℕ, ∀ {p q T:ℕ} [Fact p.Prime] [Fact q.Prime] {χ:Quad ℚ}
      (V:Axes (Geom α β)) (ιc:AA→+*ℂ) (c:ℂ)
      (hc:CutData α β T p χ) (_:B<p) (_:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ)))),
      letI := cut_number_field hc.cuts
      letI := quadratic_order (cut_degree hc.cuts)
      ∀ X:WithEis (cutField χ) p N q,
        Balanced s V hc.cuts (tame N)
          (fun ψ l v j=>Ray.Metered χ α β δ ψ l v j X J ιc F c) →
        Balanced s V hc.cuts (tame N)
          (fun ψ l v j=>Ray.Metered χ α β δ ψ l v j X J ιc F c ∧
            Pulse.Port s V δ ψ l v j X J ιc) := by
  obtain ⟨B,hB⟩:=Pulse.collected s P hN hdiv support F hd hδ hm
  refine ⟨B,?_⟩
  intro p q T hp hq χ V ιc c hc hlarge hsq
  letI := cut_number_field hc.cuts
  letI := quadratic_order (cut_degree hc.cuts)
  intro X hR
  have ho : p%8=7 := by have := hc.clean.residue; omega
  have hu := (cut_arithmetic hp.out ho hc.cuts).2
  obtain ⟨b,hmark⟩ := X.marked hu
  have hfans:CM.AxisPair.Fans X.πN:=by
    intro r hr
    obtain ⟨h,P',hP,-⟩:=hmark r hr
    exact ⟨h,P',hP⟩
  obtain ⟨hf,θ,u,ρ,δ',ω,α₀,l,g,τ,v,hθ,hE,hρ,hbij,hδ',hw,hα,hN',hdeg,hpr,hn',
    hl,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,⟨ψ,v',hψ,hv',hmatch,hgauge⟩,H⟩ := hR
  refine ⟨hf,θ,u,ρ,δ',ω,α₀,l,g,τ,v,hθ,hE,hρ,hbij,hδ',hw,hα,hN',hdeg,hpr,hn',
    hl,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,⟨ψ,v',hψ,hv',hmatch,?_⟩,H⟩
  intro x hx
  have HH:=hgauge x hx
  refine ⟨HH,?_⟩
  obtain ⟨π₀,hπ⟩:=CM.AxisPair.Facing.make X.o X.πN
  obtain ⟨σ,hσ,G,hG,z,u',D,hM⟩:=HH.mounted X.even
  obtain ⟨b₀,hem⟩:=actual_place (σ.comp ιc)
  obtain ⟨g₀,hg₀⟩:=ReciprocalSums.DescentCohomology.LocalTwo.Unram.arithmetic_frob
  obtain ⟨w,hw'⟩:=ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.tower hg₀
  obtain ⟨Z,hZ⟩:=P.normal_log
  have eg:∀ᶠ i in atTop,(v' i).val=g i :=
    hv.mono fun i hi=>(hv' i).trans hi
  letI : ∀i,Fact (l i).Prime:=fun i=>⟨(hl i).1⟩
  refine ⟨inferInstance,π₀,hπ,σ,G,hσ,hG,z,u',D,hM,b₀,g₀,w,Z,hem,hg₀,hw',hZ,?_⟩
  exact hB (X:=X) (γ:=v') (r:=l) hlarge hc hsq hπ ho hc.cuts hσ hG
    hfans hu X.odd hψ.1 hM hem hg₀ hw' hZ hpr hn'
    (eg.mono fun i hi=>by rw [hi]; exact (hl i).2.2)
    (hnext.mono fun i hi=>by rw [←hmatch (v i) (v' i) (hv' i).symm];exact hi)

end Stage
end ReciprocalSums.CrossPrime.Triad
end
