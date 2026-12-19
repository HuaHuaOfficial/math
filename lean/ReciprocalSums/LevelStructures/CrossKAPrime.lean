import ReciprocalSums.GaloisActions.CrossGAtlas
import ReciprocalSums.LevelStructures.CrossKADials
import ReciprocalSums.LocalEstimates.Germ
import ReciprocalSums.LevelStructures.CrossKAdaptive
import ReciprocalSums.LevelStructures.CrossKAIgnite
import ReciprocalSums.LevelStructures.CrossKAHub
import ReciprocalSums.LevelStructures.CrossKANoStart
import ReciprocalSums.PrimeSelection.LevelFrames

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω Quad ι Cuts)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (effective Allow)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest (std coordJ)
open ReciprocalSums.Frobenius ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves.TateImage NumberField Filter ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.DescentCohomology.Shore ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Tame ReciprocalSums.EllipticCurves
open ReciprocalSums.RayClassGroups IsLocalRing
open scoped Classical Topology nonZeroDivisors

variable {p q d j : ℕ} {α β δ : ℚ}
    {U:Axes (Geom α β)} {τ:Γ ℚ} {χ:Quad ℚ} {b:ℕ→ℤ} {M M' J:Model} {ιc:AA→+*ℂ}
    {hd:1<d} {hN:1<d^2}

theorem prime_sheet (sm:RadicalFrame α β) (ss:Packet α β) (D:ComplexFrame α β)
    [NeZero (d^2)] (h2:2∣d) (hb:Allow d b) (hFr:D.Frames hd hN b M M' J δ)
    [Fact q.Prime] (hq:q≠2) (hqN:q.Coprime (d^2))
    [Fact p.Prime] (hχ:Cuts (-(p:ℚ)) χ)
    [NumberField (cutField χ)] [Algebra.IsQuadraticExtension ℤ (𝓞 (cutField χ))]
    (hp':7<p) (hmod:p%16=7) (dr:RealBase α β U χ τ)
    (hB:divisors (ReciprocalSums.CrossPrime.Triad.Geometry.bad α β) ⊆ tame d)
    (hS:∀r∈tame d,r.Prime ∧ ¬r∣2)
    (hu:∀x:𝓞 (cutField χ),IsUnit x→x=1 ∨ x= -1)
    (hc:AxisPair.Hilbert.ClearAt M' (d^2) p)
    (X:WithEis (cutField χ) p (d^2) q)
    (h:Pulse.Occupied sm (effective d δ) χ j X J M' ιc (tame d)) : False := by
  have hp:Nat.Prime p:=Fact.out
  have ho:p%8=7:=by omega
  have ha':Allow (d^2) b:=by
    intro q hq h
    exact hb q hq (hq.dvd_of_dvd_pow h)
  have hhigh:=AxisPair.Hilbert.high_of_clear X.o X.πN hN hc
  have hα:α≠0:=ne_of_gt (sm.pos.trans sm.lt)
  have hm:β≠0:=ne_of_gt sm.pos
  have hl₀:α≠β:=ne_of_gt sm.lt
  have hΔ : (E (ι ℚ α) (ι ℚ β)).Δ≠0 := delta_ne
    ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr hα)
    ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr hm)
    (fun he=>(hl₀ ((ι ℚ).injective he)))
  obtain ⟨d',hd',hdU⟩:=uniform (A:=𝓞 (cutField χ)) hFr.2.2.2.2.1 ha' hΔ hhigh
  obtain ⟨B,hT'⟩:=hdU ιc
  obtain ⟨K,hK⟩:=hT' X.o
  obtain ⟨V,i,ρ,T,θ,he',hc',hρ,hT,hθ,ht',u₀,r₀,hp₀,δ₀,τ₀,hu₀,hr,hr',hh,
    hsize,hcon,hJ,hdet,htr,hsh,hfrob,π₀,σ,G,z,u,D₀,hrev,hσ,hcal,hmounted,
    hs,F₁,F₂,a₀,b₀,Z,hF,ha₀,hbb,hemb,hZ,E₀,φ,η,Y₀,C₀,F,c,
    hjhedge,hedge,hdial,hunit,l,hl,M₁,B₁,R,w,hdet',hmat,hlim,hres,hnz,hfull,hwidth,
    hdist,htail,hfact,A,f₁,g₁,hlb,hall⟩:=h
  let : ∀i,Fact (r₀ i).Prime:=hp₀
  obtain ⟨b₂,hb₂⟩:=ReciprocalSums.EllipticCurves.Tower.Binary.Port.align i F₂
  have hψ:=hjhedge.mono fun _ h=>And.intro h.1 h.2.2.2.2.2
  have hf:=hfrob.mono fun _ h=>h.2
  obtain ⟨n,hnK,P,Y',H₀,hP,hAssoc,hH,hpaid,hcost,hn,h₀,π,hpπ,hht,⟨Q⟩,hQ⟩:=
    ((eventually_ge_atTop K).and hall).exists
  obtain ⟨hFfull,hU⟩:=hK (n+1) (by omega)
  obtain ⟨hdomain,_,_⟩:=Horizontal.fiber_arithmetic Horizontal.two_adic_irreducible n
  obtain ⟨C,hC,hL,κ,hκ⟩:=lens_residue hpπ
  letI:CommRing C:=hC
  let : IsLocalRing C:=hL
  obtain ⟨H,hH',h₀',Y,B₀,hfed,hstrict,hL',tr,hD,hclock,k',hk,hLe,hw,Y',⟨ζ,ξx,γ,f,v',hζ,mark,hf₀,hfix,hx⟩,hstart,hband,hlarge⟩:=
    hH.ignite A he' ha₀ hb₂ hF hbb hθ ht' hh hψ hdial hZ ss hα hm hl₀ hp hmod hp' hχ hc' hρ.2 hS hB hn hT hr hf U Q hpπ κ hκ h₀ _ rfl (hQ Q).2
  have hpoints:=hH.stage he' ha₀ hb₂ hF hbb hθ ht' hr hh hf hψ hdial hζ Q H hp.pos
  have hgood :
      ∀(W:Type) (T:W→Geom α β),
        (∀w:cutGroup χ,AtInertia 2 w.val→
          w.val (coordJ ιc X.o (std (2^(n+3)) (𝓞 (cutField χ))))=
            coordJ ιc X.o (std (2^(n+3)) (𝓞 (cutField χ)))→
            ∀i,move α β w (T i)=T i) → ReciprocalSums.CrossPrime.Triad.Braid.StableSheet χ T ζ := by
    intro W T hfixT a g hg hgζ hmem
    obtain ⟨hI,hj⟩:=PrincipalTest.dyadic_j (n:=n+1) X.o X.S ho hχ ιc
      (h2.trans (dvd_pow_self _ (by decide:2≠0))) hζ a hg hgζ hmem
    exact hfixT ⟨_,hmem⟩ hI hj
  refine ReciprocalSums.CrossPrime.Triad.Shore.Compare.no_start (Q:=Q) (h₀:=h₀') (η:=η) (w:=u) (g:=Y)
    A hk hH' hLe dr hα hm hl₀ hp.pos hχ κ hpπ hκ hθ hn hh hr
    sm hS hB mark hζ hf₀ hfix hx hZ ss he' hρ.2 ha₀ hb₂ hF hpoints hclock tr hD hd' ?_
    hL' hw hstart hband hlarge
  have hgq:∀ᶠ i in (u₀:Filter ℕ), 2<r₀ i ∧ ¬r₀ i∣d^2 := by
    filter_upwards [hr.eventually (eventually_gt_atTop 2),
      hr.eventually (eventually_gt_atTop (d^2))] with i hi hi'
    exact ⟨hi, Nat.not_dvd_of_pos_of_lt (by omega) hi'⟩
  have ha':Tendsto (fun i:ℕ×ℕ=>i.1+1) (twin r₀ u₀:Filter (ℕ×ℕ)) atTop:=
    tendsto_atTop_mono (fun _=>Nat.le_succ _) (twin_first hr)
  filter_upwards [(twin_last r₀ u₀).eventually hfed,(twin_last r₀ u₀).eventually hgq,
    (twin_last r₀ u₀).eventually (hh.eventually (eventually_ge_atTop (n+1))),ha'.eventually (eventually_ge_atTop 2)]
    with μ hfed' hq' hmin hμ
  intro P' D' he₁ _ he₃
  exact Panel.fed_stage hfed' dr hθ hmin ho hχ hU
    (fun eq=>ha₀.sign hb₂ hF (hbb.symm.trans eq)) hμ hq'.1 hq'.2 hu he₁ he₃ (hgood _)

end ReciprocalSums.CrossPrime.Triad
end
