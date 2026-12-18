import DotsGoodEnds

/-! Red91. Rational projective jets at infinity, normalized by the true
common order. If the residue is O, they give all six fields of the
same curve's actual Atlas.Diagram; in particular, neither the global
nonconstant condition nor equivariance is imposed on a filled-in map. -/
set_option autoImplicit false
set_option maxHeartbeats 875000
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Atlas.Clear
open DotsMod UpperHalfPlane Filter ModularForm Function.Periodic
open scoped MatrixGroups Topology Manifold Classical
local notation "Δ" => ModularForm.discriminant

variable {N : ℕ} {a b : ℂ} {f : ℍ → ℂ} {X J : ℍ → T} {G : ℂ → T}

theorem Entry.ne_tail (h : Entry N f) (hN : 0<N) (hf : ∃ z, f z≠0) :
    ∀ᶠ z in atImInfty, f z≠0 := by
  obtain ⟨n,hn⟩ := h.slow 1
  obtain ⟨g,hg,he,hg₀⟩ := h.disk hN (γ:=1) (n:=n) hn
  have hh : (0:ℝ)<N := by exact_mod_cast hN
  have ht : Tendsto (fun z : ℍ => qParam N z) atImInfty (𝓝[≠] (0:ℂ)) :=
    (qParam_tendsto hh).comp tendsto_coe_atImInfty
  filter_upwards [ht.eventually (hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (hg₀ hf))] with z hz
  intro h0
  exact hz (by rw [he,one_smul,h0,mul_zero])

structure Jet (X : ℍ → T) (G : ℂ → T) : Prop where
  regular : ∀ i, RJet (fun t => G t i)
  primitive : G 0≠0
  represents : ∀ᶠ z in atImInfty, Same (G (qq z)) (X z)

theorem jets (h : ∀ i, Entry N (fun z => X z i)) (hN : 0<N)
    (hx : ∃ z, X z 2≠0) :
    ∃ G : ℂ → T, Jet X G := by
  obtain ⟨D,w,hw,he⟩ := common_germs Finset.univ (fun i z => X z i)
    (fun i => (h i).rational)
  let F := fun t i => w i t
  have ha : Gamma F 0 := fun i => (hw i (Finset.mem_univ _)).an
  have h₂ : ¬ ∀ᶠ t in 𝓝 (0:ℂ), F t 2=0 := by
    intro hz
    obtain ⟨z,hz',h',hne⟩ := ((qlim.mono_right nhdsWithin_le_nhds).eventually hz |>.and
      (he.and ((h 2).ne_tail hN hx))).exists
    exact mul_ne_zero h'.1 hne ((h'.2 2 (Finset.mem_univ _)).symm.trans hz')
  obtain ⟨n,G,hg,hg₀,ht⟩ := divide ha h₂
  refine ⟨G,?_,hg₀,?_⟩
  · intro i
    refine jet_cancel n (hw i (Finset.mem_univ _)) (hg i) ?_
    filter_upwards [ht] with t ht'
    simpa only [F,sub_zero] using ht' i
  · filter_upwards [he,(qlim.mono_right nhdsWithin_le_nhds).eventually ht] with z hz ht'
    have h₁ : Same (F (qq z)) (X z) := ⟨_,hz.1,fun i => hz.2 i (Finset.mem_univ _)⟩
    have h₂ : Same (F (qq z)) (G (qq z)) :=
      ⟨_,pow_ne_zero n (sub_ne_zero.mpr (qq_ne z)),ht'⟩
    exact chain (flip h₂) h₁

namespace Jet

theorem at_inf (h : Jet X G) (i : Fin 3) :
    Tendsto (fun z : ℍ => G (qq z) i) atImInfty (𝓝 (G 0 i)) :=
  (h.regular i).an.continuousAt.tendsto.comp (qlim.mono_right nhdsWithin_le_nhds)

theorem cubic (h : Jet X G) (hc : ∀ z, Cubic a b (X z)) : Cubic a b (G 0) :=
  cubic_limit (u:=fun z => G (qq z)) h.at_inf
    (h.represents.mono fun z hz => carried hz (hc z))

theorem center (h : Jet X G) (hc : ∀ z, Cubic a b (X z)) (ho : G 0 2=0) :
    Same (G 0) ![0,1,0] := by
  have he := h.cubic hc
  unfold Cubic at he
  rw [ho] at he
  have hx : G 0 0=0 := eq_zero_of_pow_eq_zero (by simpa using he.symm : G 0 0 ^ 3 = 0)
  have hy : G 0 1 ≠0 := by
    intro h'
    apply h.primitive
    funext i
    fin_cases i
    · exact hx
    · exact h'
    · exact ho
  exact ⟨G 0 1,hy,fun i => by fin_cases i <;> simp [hx,ho]⟩

theorem rationals (h : Jet X G) (i : Fin 3) : ∃ r : ℚ, G 0 i = (r:ℂ) := by
  simpa using (h.regular i).rat 0

end Jet

theorem diagram (h : ∀ i, Entry N (fun z => X z i)) (hN : 0<N)
    (hx : ∃ z, X z 2≠0) (hc : ∀ z, Cubic a b (X z))
    (g : Jet X G) (ho : G 0 2=0) :
    ∃ J : ℍ → T, Diagram a b N J := by
  have p : Plane a b N X := ⟨fun i => (h i).holo,hx,hc,
    fun γ hγ z => funext fun i => (h i).periodic γ hγ z⟩
  obtain ⟨J,e⟩ := p.extend
  have he : ∀ᶠ z in atImInfty, Same (J z) (G (qq z)) := by
    filter_upwards [g.represents,(h 2).ne_tail hN hx] with z hz h₂
    exact chain (e.agrees z fun h' => h₂ (congrFun h' 2)) (flip hz)
  refine ⟨J,e.cubic,e.local_chart,ends h hN hx e,
    ⟨G,fun i => (g.regular i).an,g.center hc ho,fun i => (g.regular i).rat,he⟩,e.moves,?_⟩
  by_contra! hsame
  obtain ⟨w,hw⟩ := hx
  have hw' : X w ≠ 0 := fun h' => hw (congrFun h' 2)
  have hh : Same (G 0) (X w) := closed (u:=fun z => G (qq z))
    (v:=fun _ => X w) g.at_inf (fun _ => tendsto_const_nhds) g.primitive hw'
    (he.mono fun z hz => chain (flip hz) (chain (hsame z w) (e.agrees _ hw')))
  exact hw ((zero_iff hh 2).mp ho)

end DotsCurve.Center.Receiver.Frey.Atlas.Clear
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.jets
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.diagram
