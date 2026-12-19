import ReciprocalSums.GaloisActions.CrossGSurvey

/-! The moving-place bound works for an arbitrary capped and locally
constant plus-row on the same quotient.  No Selmer restriction is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.WeilPairing.FixedOdd (Hand old_zero old_vertex moving_vertex)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.Braid (Motion subPlace roll roll_value height_congr roll_first roll_second)
open Radial (Tape Strict)
open ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {α β:ℚ} {e n k r N C:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)} {F:cutField χ→+*k₂}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)
    {p:ArithmeticFiber n} (Q:Lens p) {s v:Γ (cutField χ)→ℕ}
    {B:Set (Γ (cutField χ))} {u:Oˣ} {S:Finset ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {ψ:cutGroup χ→*Digit (height r)}

theorem moving_thread (hn:3≤n) (hk:0<k) (e:ℕ)
    (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (u:Oˣ) :
    ∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→
    ∀{X:GI→Q.space k→+Geom α β}, Weave.Thread (cutGroup χ) a b e X→
    ∀d:GI, 1≤C→Weave.paid (subPlace (cutGroup χ) r d) a (b ∘ atVertex r d) e
       (Weave.restrictAt (vertex r) d ((2:ℕ)^C • X)) Set.univ:=by
  obtain ⟨w,hw⟩:=eventually_atTop.1 (Moving.beam_price Q u hn hk e)
  refine ⟨w,?_⟩
  intro r hr hh ho hd ψ g t hg hv ht hs b a hb X hx d hc
  obtain ⟨hbeam,hpay⟩:=hw (height r) hh
  have hvtx:=moving_vertex hχ ho hd hg d
  have hlive:Hand (b ∘ atVertex r d):=hb.rotor_at hvtx
  have h₂:r≠2:=fun h=>ho (dvd_of_eq h)
  have hα':(α:ℚ_[r])≠0:=(map_ne_zero_iff (Rat.castHom ℚ_[r]) (Rat.castHom ℚ_[r]).injective).mpr hα
  have hm':(β:ℚ_[r])≠0:=(map_ne_zero_iff (Rat.castHom ℚ_[r])
    (Rat.castHom ℚ_[r]).injective).mpr hm
  have hl':(α:ℚ_[r])≠(β:ℚ_[r]):=(Rat.castHom ℚ_[r]).injective.ne hl
  have h₁ (y:Γ ℚ_[r]) (hy:atVertex r d y∈cutGroup χ):
      ((b ∘ atVertex r d) y).1=PadicInt.toZModPow (n+1) u.val * Clock.phase θ n (atVertex r d y):=
    roll_first u n _ hy
  have h₀ (y:Γ ℚ_[r]) (z:cutGroup χ) (hy:atVertex r d y=z.val) (h:ψ z=1):
      ((b ∘ atVertex r d) y).2=0:=by
    change (roll θ r ψ u n (atVertex r d y)).2=0
    rw [roll_second u n _ z hy,h]
    rfl
  obtain ⟨bas⟩:=Q.register k
  let localX:Γ ℚ_[r]→Triad.FixedOdd.Tangent (Q.space k) (α:ℚ_[r]) (β:ℚ_[r]) e:=fun f=>
    AddMonoidHom.mk' (fun x:Q.space k=>(⟨Triad.place α β (vertex r) d
      (X (atVertex r d f) x),by
      change (2:ℕ)^e • Triad.place α β (vertex r) d _=0
      rw [←map_nsmul,hx.apt _ (hvtx f),map_zero]⟩:OddBound.Vect (α:ℚ_[r]) (β:ℚ_[r]) e))
      (fun x y=>Subtype.ext (by
        change Triad.place α β (vertex r) d (X _ (x+y))=
          Triad.place α β (vertex r) d _+Triad.place α β (vertex r) d _
        rw [map_add,map_add]))
  have hread (f:Γ ℚ_[r]) (x:Q.space k):(localX f x).val=
      Triad.place α β (vertex r) d (X (atVertex r d f) x):=rfl
  have hloc:Loc localX:=by
    intro g
    have hn (j):∀ᶠ f in 𝓝 g,
        X (atVertex r d f) (bas j)=X (atVertex r d g) (bas j):=
      (hx.near (bas j)).pre (atVertex r d).continuous g
    filter_upwards [eventually_all.mpr hn] with f hf
    apply Triad.FixedOdd.unique bas
    intro j
    apply Subtype.ext
    rw [hread,hread,hf]
  have hlaw:ReciprocalSums.DescentCohomology.OddBound.Law (Triad.FixedOdd.rotary (α:ℚ_[r]) (β:ℚ_[r]) hbeam hlive) localX:=by
    intro g f
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change (localX (g*f) x).val=(localX g x).val+
      G5.CTSk.act (stable (α:ℚ_[r]) (β:ℚ_[r])) g (localX f (a (b (atVertex r d g))*x)).val
    exact DFunLike.congr_fun ((hx.at_place (vertex r) d).law g (hvtx g) f (hvtx f)) x
  have hcost:=hpay hα' hm' hl' h₂ (height_congr hr.out) d hθ hg hv ht hs hlive u
    (fun y hy=>Or.inl (h₁ y hy)) h₀ localX hlaw hloc
  obtain ⟨y,hy⟩:=hcost
  let z:Q.space k→+Geom (α:ℚ_[r]) (β:ℚ_[r]):=AddMonoidHom.mk' (fun v=>(y v).val) (by
    intro v w
    rw [map_add]; rfl)
  obtain ⟨l,hlc⟩:=Nat.exists_eq_add_of_le hc
  let z':Q.space k→+Geom (α:ℚ_[r]) (β:ℚ_[r]):=AddMonoidHom.mk' (fun v=>(2:ℕ)^l • z v)
    (fun v w=>by rw [map_add,smul_add])
  refine ⟨z',?_,?_⟩
  · intro v
    change (2:ℕ)^e • ((2:ℕ)^l • z v)=0
    rw [nat_comm,show (2:ℕ)^e • z v=0 from (y v).property,nat_zero]
  intro g hg _
  apply AddMonoidHom.ext
  intro v
  let φ : Geom α β→+Geom (α:ℚ_[r]) (β:ℚ_[r]) := Triad.place α β (vertex r) d
  have hgy:(2:ℕ) • φ
      (X (atVertex r d g) v) =
      G5.CTSk.act (stable (α:ℚ_[r]) (β:ℚ_[r])) g (z (a (b (atVertex r d g))*v))-z v:=by
    have ht':=congrArg (fun f:Triad.FixedOdd.Tangent (Q.space k) (α:ℚ_[r]) (β:ℚ_[r]) e=>(f v).val) (hy g).symm
    simp only [AddMonoidHom.nsmul_apply,AddMonoidHom.sub_apply,Triad.FixedOdd.rotary_at] at ht'
    exact ht'
  change φ
      (((2:ℕ)^C • X) (atVertex r d g) v)=
    G5.CTSk.act (stable (α:ℚ_[r]) (β:ℚ_[r])) g ((2:ℕ)^l • z (a (b (atVertex r d g))*v)) -
      ((2:ℕ)^l • z v)
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul,hlc,add_comm 1 l,
    pow_add,pow_one,mul_smul,hgy,nat_sub]
  exact congrArg (fun t=>t-((2:ℕ)^l • z v))
    (map_nsmul (G5.CTSk.actHom (stable (α:ℚ_[r]) (β:ℚ_[r])) g) ((2:ℕ)^l) _).symm


open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo

theorem moving_split (hn:3≤n) (hk:0<k) (e:ℕ)
    (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (u:Oˣ) :
    ∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→
    ∀{X:GI→Q.space k→+Geom α β}, Weave.Thread (cutGroup χ) a b e X→
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a→
    ∀{J:Type} [Fintype J] (M:Dial J (Q.space k))
      {Y:GI→Q.space k→+Geom α β}, Weave.Thread (cutGroup χ) a (-b) e Y→
    ∀d:GI, 1≤C→ReciprocalSums.WeilPairing.Descent.Split (subPlace (cutGroup χ) r d) (2^e)
      (ReciprocalSums.EllipticCurves.Tower.Binary.Compass.localValue (vertex r) d
        (Weave.cup M hα hm hl e a b ((2:ℕ)^C • X) Y)):=by
  obtain ⟨w,hw⟩:=moving_thread Q (C:=C) hn hk e hχ hθ hα hm hl u
  refine ⟨w,?_⟩
  intro r hr hh ho hd ψ g t hg hv ht hs b a hb X hx ha J hf M Y hy d hc
  rw [Weave.cup_at M hα hm hl (vertex r) d (place_ne_zero _ hα) (place_ne_zero _ hm) ((placeMap _).injective.ne hl)]
  exact Weave.left_total M _ _ _ ha (hy.at_place (vertex r) d)
    (hw hh ho hd hg hv ht hs hb hx d hc)

end ReciprocalSums.CrossPrime.Triad.Braid
end
