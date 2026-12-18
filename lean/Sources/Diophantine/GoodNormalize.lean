import DotsGoodTranslate

/-! Red93a. The translation preserves both the global arithmetic
coordinate class and the already chosen local rational jets. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Atlas.Clear
open DotsMod UpperHalfPlane Filter
open scoped MatrixGroups Topology Classical

namespace Shift
variable (D : Shift) {P : T} {N : ℕ} {X : ℍ → T} {G : ℂ → T}

theorem entry (h : ∀ i, Entry N (fun z => X z i)) :
    ∀ i, Entry N (fun z => D.turn (X z) i) := by
  have hu : Entry N (fun _ => (D.u:ℂ)) := Entry.rat _
  have hv : Entry N (fun _ => (D.v:ℂ)) := Entry.rat _
  have ha : Entry N (fun _ => (D.a:ℂ)) := Entry.rat _
  have hb : Entry N (fun _ => (D.b:ℂ)) := Entry.rat _
  have d : Entry N (fun z => D.den (X z)) := by
    by_cases ht : D.two
    · simp only [den,ht,if_true]
      exact ((h 1).sub (hv.times (h 2))).times (h 2)
    · simp only [den,ht,if_false]
      exact (h 0).sub (hu.times (h 2))
  have n : Entry N (fun z => D.num (X z)) := by
    by_cases ht : D.two
    · simp only [num,ht,if_true]
      have m1 := ((h 0).pow 2).plus ((hu.times (h 0)).times (h 2))
      have m2 := m1.plus ((hu.pow 2).times ((h 2).pow 2))
      have m3 := m2.plus ((ha.times ((h 0).plus (hu.times (h 2)))).times (h 2))
      exact (m3.plus (hb.times ((h 2).pow 2))).sub ((h 1).times (h 2))
    · simp only [num,ht,if_false]
      exact (h 1).plus ((hu.plus hv).times (h 2))
  have w : Entry N (fun z => D.mid (X z)) :=
    ((((n.pow 2).plus (n.times d)).sub ((ha.plus hu).times (d.pow 2))).times
      (h 2)).sub ((d.pow 2).times (h 0))
  intro i
  fin_cases i
  · exact d.times w
  · exact (((n.times (h 0)).sub (d.times (h 1))).times (d.pow 2)).sub ((d.plus n).times w)
  · exact (d.pow 3).times (h 2)

theorem jets (h : Jet X G)
    (hx : G 0 0=D.u*G 0 2) (hy : G 0 1=D.v*G 0 2) (hz : G 0 2≠0) :
    Jet (D.turn ∘ X) (D.turn ∘ G) := by
  refine ⟨?_,(D.at_point hx hy hz).2,h.represents.mono fun z e => D.congr e⟩
  have g := h.regular
  have hu := RJet.const D.u
  have hv := RJet.const D.v
  have ha := RJet.const D.a
  have hb := RJet.const D.b
  have d : RJet (fun z => D.den (G z)) := by
    by_cases ht : D.two
    · simp only [den,ht,if_true]
      exact ((g 1).sub (hv.mul (g 2))).mul (g 2)
    · simp only [den,ht,if_false]
      exact (g 0).sub (hu.mul (g 2))
  have n : RJet (fun z => D.num (G z)) := by
    by_cases ht : D.two
    · simp only [num,ht,if_true]
      exact (plus_jet (plus_jet (plus_jet (plus_jet ((g 0).pow 2)
        ((hu.mul (g 0)).mul (g 2))) ((hu.pow 2).mul ((g 2).pow 2)))
        ((ha.mul (plus_jet (g 0) (hu.mul (g 2)))).mul (g 2)))
        (hb.mul ((g 2).pow 2))).sub ((g 1).mul (g 2))
    · simp only [num,ht,if_false]
      exact plus_jet (g 1) ((plus_jet hu hv).mul (g 2))
  have w : RJet (fun z => D.mid (G z)) :=
    (((plus_jet (n.pow 2) (n.mul d)).sub ((plus_jet ha hu).mul (d.pow 2))).mul
      (g 2)).sub ((d.pow 2).mul (g 0))
  intro i
  fin_cases i
  · exact d.mul w
  · exact (((n.mul (g 0)).sub (d.mul (g 1))).mul (d.pow 2)).sub ((plus_jet d n).mul w)
  · exact (d.pow 3).mul (g 2)

theorem away (h : Jet X G) (hN : 0<N) (he : ∀ i, Entry N (fun z => X z i))
    (hc : ∀ z, Cubic D.a D.b (X z)) (hn : ∃ z, X z 0 ≠ (D.u:ℂ)*X z 2)
    (hx : G 0 0=D.u*G 0 2) (hy : G 0 1=D.v*G 0 2) (hz : G 0 2≠0) :
    ∃ z, D.turn (X z) 2≠0 := by
  have hh : Entry N (fun z => X z 0-(D.u:ℂ)*X z 2) :=
    (he 0).sub ((Entry.rat D.u).times (he 2))
  obtain ⟨w,hw⟩ := hn
  have hs := hh.ne_tail hN ⟨w,sub_ne_zero.mpr hw⟩
  have hj := D.jets h hx hy hz
  have h₀ : (D.turn ∘ G) 0 1 ≠ 0 := by
    rw [Ne,zero_iff (hj.center (fun z => D.cubic (hc z)) (D.at_point hx hy hz).1)]
    exact one_ne_zero
  obtain ⟨z,hz₁,hz₂,hz₃,hz₄⟩ :=
    (hs.and (((hj.at_inf 1).eventually_ne h₀).and
      (((h.at_inf 2).eventually_ne hz).and h.represents))).exists
  have h₃ : X z 2≠0 := fun e => hz₃ ((zero_iff hz₄ 2).mpr e)
  have hn₁ : D.den (X z)≠0 := by
    intro heq
    have e := D.line (hc z)
    rw [heq,zero_mul] at e
    have h₄ : D.num (X z)=0 := (mul_eq_zero.mp e).resolve_right hz₁
    exact hz₂ ((zero_iff (D.congr hz₄) 1).mpr (by simp [turn,heq,h₄]))
  exact ⟨z,mul_ne_zero (pow_ne_zero 3 hn₁) h₃⟩

end Shift
end DotsCurve.Center.Receiver.Frey.Atlas.Clear
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.Shift.entry
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.Shift.jets
end

/-! Red93b. Start at the original two-j expression on the given
semistable integral model. Translate exactly the rational residue at
infinity if necessary. The level, curve, and all cusp widths are
unchanged. Neither existence of a parametrization nor the value of
the modular degree is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Atlas
open DotsMod UpperHalfPlane Filter Clear CM.Return.Landing
open scoped MatrixGroups Topology Classical

theorem from_raw {N : ℕ} (hN : 1<N) {a b : ℚ}
    (hb : b≠0) (hn : (4*a+1)^2 ≠ 64*b)
    (X : ℍ → T) (h : ∀ i, Entry N (fun z => X z i))
    (hc : ∀ z, Cubic (a:ℂ) (b:ℂ) (X z))
    (hx : ∃ z w, X z 2≠0 ∧ X w 2≠0 ∧ X z 0 * X w 2 ≠ X w 0 * X z 2) :
    ∃ J : ℍ → T, Diagram (a:ℂ) (b:ℂ) N J := by
  obtain ⟨z,w,hz,hw,hne⟩ := hx
  have hp : 0<N := by omega
  obtain ⟨G,hG⟩ := jets h hp ⟨z,hz⟩
  by_cases ho : G 0 2=0
  · exact diagram h hp ⟨z,hz⟩ hc hG ho
  choose r hr using hG.rationals
  let u := r 0/r 2
  let v := r 1/r 2
  have hu : G 0 0/G 0 2 = (u:ℂ) := by rw [hr,hr]; exact (Rat.cast_div _ _).symm
  have hv : G 0 1/G 0 2 = (v:ℂ) := by rw [hr,hr]; exact (Rat.cast_div _ _).symm
  have ht := scaled _ _ _ (hG.cubic hc) ho
  rw [hu,hv] at ht
  let D : Clear.Shift := ⟨a,b,u,v,ht,Rat.cast_ne_zero.mpr hb,by exact_mod_cast hn⟩
  have h₁ : G 0 0=(D.u:ℂ)*G 0 2 := (div_eq_iff ho).mp hu
  have h₂ : G 0 1=(D.v:ℂ)*G 0 2 := (div_eq_iff ho).mp hv
  have hs : ∃ x, X x 0≠(D.u:ℂ)*X x 2 := by
    by_contra! e
    apply hne
    rw [e z,e w]
    ring
  have hh : ∀ x, Cubic D.a D.b (X x) := hc
  exact diagram (X:=D.turn ∘ X) (D.entry h) hp (D.away hG hp h hh hs h₁ h₂ ho)
    (fun x => D.cubic (hh x)) (D.jets hG h₁ h₂ ho) (D.at_point h₁ h₂ ho).1

theorem from_model {N : ℕ} (hN : 1<N) {a b : ℚ}
    (hb : b≠0) (hn : (4*a+1)^2 ≠ 64*b)
    (M : Model) (hc : ∀ z:ℍ, Cubic (a:ℂ) (b:ℂ) (chart M N z))
    (hx : ∃ z w:ℍ, chart M N z 2≠0 ∧ chart M N w 2≠0 ∧
      chart M N z 0 * chart M N w 2 ≠ chart M N w 0 * chart M N z 2) :
    ∃ J : ℍ → T, Diagram (a:ℂ) (b:ℂ) N J :=
  from_raw hN hb hn (fun z => chart M N z) (Entry.genuine M hN) hc hx

end DotsCurve.Center.Receiver.Frey.Atlas
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.from_raw
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.from_model
