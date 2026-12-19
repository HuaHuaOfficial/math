import ReciprocalSums.ModularForms.CrossHSettle
import ReciprocalSums.ModularForms.CrossHWitness
import ReciprocalSums.ModularForms.CrossHDirect
import ReciprocalSums.ModularForms.CrossHInfinity

/-! A primitive nonzero sum on the actual curve, using the
same two embeddings, conductor, germ and deletion parameters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ReciprocalSums.CrossPrime.Triad.ComplexFrame
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.AxisPair CM.Tate CM.Velu CM.Dyadic CM.Return CM.QSeries CM.QSeries.Jet
open CM.Return.Landing (Model)
open UpperHalfPlane Filter
open ReciprocalSums.Frobenius (AA)
open scoped Classical Topology nonZeroDivisors TensorProduct
local notation "K₂" => ℂ_[2]

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [CharZero A] {p N q:ℕ} {f:Form p N} {o:Oriented A f}
    {π:A→+*ZMod N} [NeZero N] {S:DyadicAt p π}
    [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {M:Model} {α β δ:ℚ} (F:ComplexFrame α β)

theorem read_odd (hN:1<N) (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (support:Series.Supports (E α β) N) (hm:Balanced α β)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (h:F.Match M N 0 δ)
    {σ:ℂ→+*K₂} (hσ:∀ x, σ (o.i x)=incl (S.e x))
    (hp:p%8=7) (hfans:Fans π) (hu:∀x:A,IsUnit x→x=1∨x= -1)
    (hc:(tame N).toList.prod^2 ∣ N) :
    ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n →
      ∀(D:Fibre S.e o (n+1))(R:Reps A N q)(ιc:AA→+*ℂ)
        (τ:ℕ→CM.Disk A (n+1)≃CM.Disk A (n+1)), Acts D π R τ →
        (∀ j, Triad.read ιc M α β (D.genuine π R (twin n j))= -Triad.read ιc M α β (D.genuine π R j)) ∧
        ∀ j, ‖onDisk τ (Return.picked σ ∘ D.genuine π R) j (tree (tame N).toList) -
          Triad.tag (σ.comp ιc) (δ:K₂) (Triad.read ιc M α β (D.genuine π R j))‖≤2/3 := by
  have h2 := support.1
  obtain ⟨r,hr⟩ := (Quay.overs o S _).mp
    (F.settle (o:=o) (S:=S) hN hα hβ hab support hm hd hδ h hσ hp hfans hc)
  obtain ⟨b,hb⟩ := chart_safe o M hN (Filter.Eventually.mono h fun _ h => h.1)
  obtain ⟨hpM,_⟩ := F.param_at_infty hN (allow_zero N) hd h
  refine ⟨max r b,fun n hn D R ιc τ ha => ?_⟩
  have hS : Safe D N M := by
    intro I u z hi hz
    exact hb (((le_max_right r b).trans hn).trans (Nat.le_succ n)) hi hz
  refine ⟨F.exact_odd hα hβ hab hpM hS h2 hp hfans ιc R,?_⟩
  intro j
  obtain ⟨y,v,hF⟩ := fits D (J:=R.rep j.1) hp h2 (R.hN _) hfans j.2
  let z : ℍ := ⟨_,upper hF.pos⟩
  have hz : o.i y=o.i (2*v)*(z:ℂ) := (mul_div_cancel₀ _ (det_ne hF.pos)).symm
  have hv := hr n ((le_max_left _ _).trans hn) D _ _ y v z (R.hN _) hF hz
  have ht := F.fits_tag hα hβ hab hpM hS h2 hp hF hz ιc σ (δ:K₂)
  rw [←Quay.actual_tree σ hc ha h2 hu hF hz hv.1,ht,norm_sub_rev]
  simpa only [Quay.scalar,map_div₀,map_neg,map_ratCast] using hv.2

theorem primitive_group (hN:1<N) (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (support:Series.Supports (E α β) N) (hm:Balanced α β)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (h:F.Match M N 0 δ)
    (hratio:‖1-((β/α:ℚ):ℚ_[2])‖≤1/4) (S:DyadicAt p π) (o:Oriented A f)
    (hp:p%8=7) (hfans:Fans π) (hu:∀x:A,IsUnit x→x=1∨x= -1)
    (hc:(tame N).toList.prod^2 ∣ N) :
    ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n →
      ∀(D:Fibre S.e o (n+2))(R:Reps A N q)(ιc:AA→+*ℂ)
        (τ:ℕ→CM.Disk A (n+2)≃CM.Disk A (n+2)), Acts D π R τ →
        ∀ (a:ClassGroup A→ℤ_[2]) (b:ℕ→ℤ_[2]), (∀r∈tame N,b r≠0) →
        (∀ r∈tame N, ∀ d, coord a (τ r d)=coord a d + red (n+2) (b r)) →
        charge b (tame N).toList<2^n →
        ∀(L:Type)[Field L][CharZero L](θ:AddChar (ZMod (2^(n+2))) L),θ.IsPrimitive →
          ∑ v, θ (coord a v) ⊗ₜ[ℤ] Triad.read ιc M α β (D.genuine π R v) ≠ 0 := by
  obtain ⟨σ,hσ⟩ := Tate.place S o
  obtain ⟨k,hk⟩ := F.read_odd (o:=o) (S:=S) (q:=q) hN hα hβ hab support hm hd hδ h hσ hp hfans hu hc
  refine ⟨k,?_⟩
  intro n hn D R ιc τ ha a b hb ht hcharge L iL iL' θ hθ
  obtain ⟨hhalf,hread⟩ := hk (n+1) (hn.trans (Nat.le_succ _)) D R ιc τ ha
  have heδ : ‖(δ:K₂)‖=‖(δ:ℚ_[2])‖ := by
    have hv : ‖algebraMap ℚ_[2] K₂ (δ:ℚ_[2])‖ = ‖(δ:ℚ_[2])‖ :=
      PadicComplex.norm_extends' 2 (δ:ℚ_[2])
    rwa [map_ratCast] at hv
  have hw := Triad.strong_witness a S o hσ R hp hu hα hm.1.le hratio support.1 D ιc hb ht
    hcharge (Triad.read ιc M α β) (Rat.cast_ne_zero.mpr hd) (heδ.trans_le hδ) hhalf hread
  exact Triad.of_row hθ a (Triad.read ιc M α β ∘ D.genuine π R) hw

end ReciprocalSums.CrossPrime.Triad.ComplexFrame
