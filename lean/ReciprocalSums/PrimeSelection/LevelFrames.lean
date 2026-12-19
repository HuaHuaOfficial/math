import ReciprocalSums.LevelStructures.CrossKClear
import ReciprocalSums.LevelStructures.CrossKMatch
import ReciprocalSums.ModularForms.CrossHNarrow
import ReciprocalSums.LevelStructures.CrossKSupport
import ReciprocalSums.LevelStructures.CrossKStream
import ReciprocalSums.Modularity.HingeB

/-! Synchronize original and fully depleted charts at the actual level and
its square. Every table reads the same local Euler coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.ComplexFrame
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (tame)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (Allow allow_zero effective effective_ne effective_int)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge (OpenAt opens scaledOdd)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert (ClearAt clean_at_all)
open UpperHalfPlane Filter
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (chart)
open scoped Classical
variable {α β δ:ℚ} (D:ComplexFrame α β) {N d:ℕ} {b:ℕ→ℤ}
theorem chart_scale (d:ℕ) (δ:ℚ) :
    ((effective d δ:ℚ):ℂ)/D.r=scaledOdd d ((δ:ℂ)/D.r):=by
  simp only [scaledOdd,effective,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
  ring

def Frames (hd:1<d) (hN:1<d^2) (b:ℕ→ℤ)
    (M M' J:Model) (δ:ℚ) : Prop :=
  δ≠0 ∧ ‖((effective d δ:ℚ):ℚ_[2])‖≤1 ∧
  D.Match J (d^2) 0 (effective d δ) ∧
  D.Param M hd b ((δ:ℂ)/D.r) ∧
  D.Param M' hN b ((δ:ℂ)/D.r) ∧
  D.Param J hN 0 (scaledOdd d ((δ:ℂ)/D.r)) ∧
  ∃B:ℕ,∀p>B,p.Prime→OpenAt M d p ∧ ClearAt M' (d^2) p ∧ ClearAt J (d^2) p

theorem synchronized (hd:1<d) (h2:2∣d)
    (hb:Allow d b) (hc:δ≠0) (hp:D.Modular d b δ) :
    ∃(hN:1<d^2)(M M' J:Model)(δ':ℚ),
      D.Modular d b δ' ∧
      (∀ᶠ z:ℍ in atImInfty, chart M d z 2≠0) ∧
      (∀ᶠ z:ℍ in atImInfty, chart M' (d^2) z 2≠0) ∧
      D.Frames hd hN b M M' J δ':=by
  obtain ⟨c,hc',hsmall,hmain⟩:=D.normalize_any hc hp
  have hN:1<d^2:=by nlinarith
  have ha:=hb
  have ha':Allow (d^2) b:=by
    intro q hq h
    exact ha q hq (hq.dvd_of_dvd_pow h)
  obtain ⟨M,hM,hi⟩:=D.at_any hd hc' ha hmain
  obtain ⟨M',hM',hi'⟩:=D.at_any hN hc' ha' (D.inflate hmain)
  have hm:D.Modular (d^2) 0 (effective d c):=by
    simpa only [Nat.cast_one,one_mul] using D.cleared_modular hd h2 ha hmain 1
  have hn:=effective_ne d hc'
  obtain ⟨J,hJ⟩:=D.match_period hN (allow_zero _) hn hm
  have hparam:D.Param J hN 0 (scaledOdd d ((c:ℂ)/D.r)):=by
    rw [←D.chart_scale]
    exact (D.param_at_infty hN (allow_zero _) hn hJ).1
  obtain ⟨x,hx⟩:=opens M hd hi
  obtain ⟨y,hy⟩:=clean_at_all M' hN hi'
  obtain ⟨z,hz⟩:=clean_at_all J hN (hJ.mono fun _ h=>h.1)
  refine ⟨hN,M,M',J,c,hmain,hi,hi',hc',effective_int d (hsmall.trans (by norm_num)),hJ,hM,hM',hparam,
    max x (max y z),?_⟩
  intro p hp' hp₀
  exact ⟨hx p (by omega) hp₀,hy p (by omega) hp₀,hz p (by omega) hp₀⟩

theorem acquire (hd:1<d) (h2:2∣d)
    (hb:Allow d b) (hc:δ≠0) (hp:D.Modular d b δ) :
    ∃(hN:1<d^2)(M M' J:Model)(δ':ℚ),D.Frames hd hN b M M' J δ':=by
  obtain ⟨hN,M,M',J,c,_,_,_,hf⟩:=D.synchronized hd h2 hb hc hp
  exact ⟨hN,M,M',J,c,hf⟩

theorem raised (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (ho:Series.OddSource (E α β) (Series.level α β)) :
    ∃ (d:ℕ) (hd:1<d) (hN:1<d^2) (M M' J:Model) (δ':ℚ),
      2∣d ∧ Series.Supports (E α β) d ∧
        Allow d (Series.recorded (E α β)) ∧
        D.Frames hd hN (Series.recorded (E α β)) M M' J δ' := by
  obtain ⟨d,δ,hd,hs,hδ,hmod⟩:=D.narrow ha hb hab ho
  have hw:=Series.allow_recorded (E α β) d
  obtain ⟨hN,M,M',J,δ',hsync⟩:=D.acquire hd hs.1 hw hδ hmod
  exact ⟨d,hd,hN,M,M',J,δ',hs.1,hs,hw,hsync⟩

theorem from_modularity (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (hmod:OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem) :
    ∃ (d:ℕ) (hd:1<d) (hN:1<d^2) (M M' J:Model) (δ':ℚ),
      2∣d ∧ Series.Supports (E α β) d ∧
        Allow d (Series.recorded (E α β)) ∧
        D.Frames hd hN (Series.recorded (E α β)) M M' J δ' := by
  let : (E α β).IsElliptic:=elliptic ha hb hab
  exact D.raised ha hb hab (Series.modular_source hmod (Series.supports ha hb hab))

theorem enriched (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (ho:Series.OddSource (E α β) (Series.level α β)) :
    ∃ (d:ℕ) (hd:1<d) (hN:1<d^2) (M M' J:Model) (δ':ℚ),
      Series.Supports (E α β) d ∧ D.Modular d (Series.recorded (E α β)) δ' ∧
      (∀ᶠ z:ℍ in atImInfty, chart M d z 2≠0) ∧
      (∀ᶠ z:ℍ in atImInfty, chart M' (d^2) z 2≠0) ∧
      D.Frames hd hN (Series.recorded (E α β)) M M' J δ' := by
  obtain ⟨d,δ,hd,hs,hδ,hmod⟩:=D.narrow ha hb hab ho
  obtain ⟨hN,M,M',J,c,hf⟩:=D.synchronized hd hs.1 (Series.allow_recorded _ _) hδ hmod
  exact ⟨d,hd,hN,M,M',J,c,hs,hf⟩

end ReciprocalSums.CrossPrime.Triad.ComplexFrame
