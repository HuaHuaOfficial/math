import ReceiverVertical

/-! Exact multiplier rings inside ℂ, not only after intersecting with
the old order. The finite nonzero submodule argument applies to every
neighbour and its level sublattice. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open NumberField
open scoped Classical nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p N q : ℕ}
variable {f : Form p N}

/-- Full multiplier criterion for any nonzero subgroup of the image. -/
theorem multipliers (o : Oriented (𝓞 K) f) (H : AddSubgroup (𝓞 K))
    (h : ∃ x ∈ H, x ≠ 0) (z : ℂ) :
    Stable (H.map o.i.toAddMonoidHom) z ↔ ∃ a, o.i a = z ∧ Stable H a := by
  constructor
  · intro hz
    obtain ⟨x,hx,hx'⟩ := h
    have hx0 : o.i x ≠ 0 := fun he => hx' (o.inj (he.trans (map_zero _).symm))
    have hz' : IsIntegral ℤ z := by
      let S := H.toIntSubmodule.map o.i.toAddMonoidHom.toIntLinearMap
      have hfg : S.FG := (IsNoetherian.noetherian H.toIntSubmodule).map _
      have hn : S ≠ ⊥ := by
        intro he
        have hm : o.i x ∈ S := ⟨x,hx,rfl⟩
        rw [he] at hm
        exact hx0 hm
      exact isIntegral_of_smul_mem_submodule S hn hfg z hz
    obtain ⟨y,_,hy⟩ := hz (o.i x) ⟨x,hx,rfl⟩
    let j : K →+* ℂ := IsFractionRing.lift o.inj
    let w : K := (y:K) / x
    have jp (t : 𝓞 K) : j t = o.i t := IsFractionRing.lift_algebraMap _ _
    have hj : j w = z := by
      rw [show w = (y:K)/x by rfl,map_div₀,jp,jp]
      exact (div_eq_iff hx0).mpr hy
    have hw : IsIntegral ℤ w := by
      apply (isIntegral_algHom_iff j.toIntAlgHom j.injective).mp
      exact hj.symm ▸ hz'
    let a : 𝓞 K := ⟨w,hw⟩
    have ha : o.i a = z := (jp a).symm.trans hj
    refine ⟨a,ha,?_⟩
    intro b hb
    obtain ⟨c,hc,hc'⟩ := hz (o.i b) ⟨b,hb,rfl⟩
    have he : o.i c = o.i (a*b) := by rw [map_mul,ha];exact hc'
    exact o.inj he ▸ hc
  rintro ⟨a,rfl,ha⟩ _ ⟨b,hb,rfl⟩
  exact ⟨a*b,ha b hb,map_mul o.i a b⟩

theorem conductor_q (o : Oriented (𝓞 K) f) [hq : Fact q.Prime]
    (e : Split (𝓞 K) q) {I : Ideal (𝓞 K)} (h : Clean I q) (d : (ZMod q)ˣ)
    (z : ℂ) :
    Stable ((e.sublat I (some d)).map o.i.toAddMonoidHom) z ↔
      ∃ a : ℤ, ∃ y ∈ (f.lat 1).range, z = (a : ℂ) + q*y := by
  obtain ⟨x,hx,hx'⟩ := e.pair_onto h d 1
  have hn : ∃ x ∈ e.sublat I (some d), x ≠ 0 := by
    refine ⟨x,?_,?_⟩
    · exact (e.mem_left _ _).mpr ⟨x.property,by rw [hx,hx',mul_one]⟩
    intro h0
    exact zero_ne_one ((map_zero e.r).symm.trans ((congrArg e.r h0).symm.trans hx'))
  rw [multipliers o _ hn]
  simp_rw [e.vertical h d]
  constructor
  · rintro ⟨w,rfl,a,b,rfl⟩
    exact ⟨a,o.i b,(o.image _).mp ⟨_,rfl⟩,by simp⟩
  rintro ⟨a,y,hy,rfl⟩
  obtain ⟨b,rfl⟩ := (o.image _).mpr hy
  exact ⟨(a:𝓞 K)+q*b,by simp,a,b,rfl⟩

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.multipliers
#print axioms DotsCurve.Center.Receiver.CM.conductor_q