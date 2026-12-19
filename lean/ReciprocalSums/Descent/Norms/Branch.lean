import ReciprocalSums.Descent.Norms.Landing
import ReciprocalSums.CMForms.CMBranch
import ReciprocalSums.Descent.TubeRoom
import ReciprocalSums.CMForms.CMClasswise

/-! Literal identification of the moving polynomial with the residue
read in the old marked fibre. The letters are *not* distinct: each
Euler prime is taken twice, and no commutation of disk permutations
is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [CharZero A] {p N n q:ℕ} {f:Form p N} {o:Oriented A f}
    {π:A→+*ZMod N} [NeZero N] {S:DyadicAt p π}
    {D:Fibre S.e o (n+1)} {R:Reps A N q}
    {τ:ℕ→Disk A (n+1) ≃ Disk A (n+1)}
    {j j':Disk A (n+1)} {s:List ℕ} {σ:ℂ→+*K₂} {z:ℍ} {y v:A}

theorem end_walk (F:Disk A (n+1)→K₂)
    (ha:Acts D π R τ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1∨x= -1)
    (hj:Align D π R j j' s) (w:Word) (hw:∀r∈w,r∈tame N) :
    ∃(t:Word)(k:Disk A (n+1)), t.prod=s.prod*w.prod ∧
      Align D π R j k t ∧ walk τ F j' w=F k := by
  induction w generalizing s j' with
  | nil => exact ⟨s,j',by simp,hj,rfl⟩
  | cons r w ih =>
    obtain ⟨t,k,ht,hk,he⟩ := ih
      (hj.extend ha hd hu (hw _ List.mem_cons_self))
      (fun _ h => hw _ (List.mem_cons_of_mem _ h))
    refine ⟨t,k,?_,hk,he⟩
    rw [ht,List.prod_cons,List.prod_cons]
    ring

variable [Ring.HasFiniteQuotients A]

theorem branch_at (σ:ℂ→+*K₂) (hf:Fits D (R.rep j.1).val j.2 y v)
    (hz:o.i y=o.i (2*v)*(z:ℂ))
    (hj:Align D π R j j' s) (hs:s.prod∣N) :
    Return.picked σ (D.genuine π R j') =
      σ (chartFn (scaleZ s.prod (ne_zero_of_dvd_ne_zero (NeZero.ne _) hs) z)) := by
  have hi := R.hN j.1
  have he : ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π (D.orbit (R.rep j.1).val j.2) =
      D.orbit ((R.rep j.1).val*RingHom.ker π) j.2 := by
    rw [hi.ker_inf];exact D.toSplit.same_line π _
  have hL := hf.L
  rw [he] at hL
  have ht := Runs.middle hs hf.H hL hf.pos
  have hx : o.i ((s.prod:A)*y) =
      o.i (2*v)*(scaleZ s.prod (ne_zero_of_dvd_ne_zero (NeZero.ne _) hs) z:ℂ) := by
    rw [map_mul,map_natCast,hz,scale_value];ring
  have hv := (ht.shape (det_ne hf.pos) hx).j
  rw [hj.point,branch_kernel π hs,mul_comm (RingHom.ker _)]
  change σ (Return.cusp ((D.orbit ((R.rep j.1).val * RingHom.ker (Head.part π hs))
    j.2).map o.i.toAddMonoidHom)) = _
  rw [← inv_inv (Return.cusp _),hv]
  unfold jj chartFn
  rw [inv_div]

theorem actual_tree (σ:ℂ→+*K₂) (hc:(tame N).toList.prod^2∣N)
    (ha:Acts D π R τ) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1∨x= -1)
    (hf:Fits D (R.rep j.1).val j.2 y v)
    (hz:o.i y=o.i (2*v)*(z:ℂ)) (hr:regular N z) :
    place σ N z (depleted N) =
      onDisk τ (Return.picked σ ∘ D.genuine π R) j (tree (tame N).toList) := by
  apply match_tree
  intro w hw hh
  have hprod := dvd_trans hh hc
  obtain ⟨t,k,ht,hk,he⟩ := end_walk (Return.picked σ ∘ D.genuine π R)
    ha hd hu (Align.empty j) w hw
  rw [List.prod_nil,one_mul] at ht
  rw [he,←ht,place_live hr σ (show t.prod ∣ N by rwa [ht])]
  exact (branch_at σ hf hz hk (show t.prod ∣ N by rwa [ht])).symm


variable [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {M:Model} {m δ:ℚ} {L:PeriodPair} {α β:ℂ}
    (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β)

theorem regular_tail (hN:1<N) (hd:2∣N)
    (hn:∀ᶠ z:ℍ in atImInfty, Landing.chart M N z 1≠0) :
    ∀ᶠ z:ℍ in levels o S, Landing.chart M N z 1≠0 := by
  obtain ⟨k,hk⟩ := chart_safe o (fun _ : Fin 3 => M 1) hN hn
  apply (overs o S _).mpr
  refine ⟨k,fun n hn D I u y v z hi hf hz => ?_⟩
  exact hk (hn.trans (Nat.le_succ _)) (hi.smaller hd) (hf.H.shape (det_ne hf.pos) hz)

theorem settle (hN:1<N) (support:supports m N) (hm:‖1-(m:ℚ_[2])‖<1)
    (he:WP.lam L α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (h:Match E M m δ N)
    (hσ:∀ x, σ (o.i x)=incl (S.e x)) (hp:p%8=7) (hfans:Fans π)
    (hc:(tame N).toList.prod^2 ∣ N) :
    ∀ᶠ z in levels o S, regular N z ∧
      ‖σ (scalar M N δ z)-place σ N z (depleted N)‖ ≤ 2/3 := by
  have h2 := support 2 Nat.prime_two (bad_even m)
  obtain ⟨x,y,W,hy,hxy,hw,hn,ht⟩ := start E hN support hm he hd hδ h
  obtain ⟨e,r,hr,he'⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  have hu : N=r*2^e := he'.trans (mul_comm _ _)
  have hd' : r∣N := ⟨_,hu⟩
  have hs := sound o S hσ hp h2 hfans hr hd'
  have hreg : ∀ᶠ z in levels o S, regular N z :=
    (exists_site o S hσ hp h2 hfans).mono (fun _ h' => all_regular h')
  refine hreg.and (hs.transmit hu hr hc hy hxy hw (fun z => σ (scalar M N δ z)) ?_)
  change ∀ᶠ z in levels o S, place σ N z x=place σ N z y * σ (scalar M N δ z)
  filter_upwards [hreg,regular_tail (o:=o) (S:=S) hN h2 hn] with z hz hv
  rw [place,dite_eq_left hz,RingHom.comp_apply,RingHom.comp_apply,ht z hz hv,map_mul]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
end

/-! Primitive CM sums for the true group-valued map. The only
complex input about M used below is a local equality at infinity.
Neither a congruence at CM points nor a nontorsion input is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Velu UpperHalfPlane Filter Return Return.Landing Jet
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors TensorProduct
local notation "K₂" => ℂ_[2]

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [CharZero A] {p N q K:ℕ} {f:Form p N} {o:Oriented A f}
    {π:A→+*ZMod N} [NeZero N] {S:DyadicAt p π}
    [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {M:Model} {m ε δ:ℚ} {L:PeriodPair} {α β:ℂ}
    (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β)

theorem sample_small (s:Sample K ε m) : ‖1-(m:ℚ_[2])‖<1 := by
  have he : ‖algebraMap ℚ_[2] K₂ (1-(m:ℚ_[2]))‖ = ‖1-(m:ℚ_[2])‖ :=
    PadicComplex.norm_extends' 2 (1-(m:ℚ_[2]))
  rw [←he,map_sub,map_one,map_ratCast]
  exact (Tube.sample_bound s).trans_lt (by norm_num)

theorem read_odd (hN:1<N) (support:supports m N) (s:Sample K ε m)
    (he:WP.lam L α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (h:Match E M m δ N) {σ:ℂ→+*K₂} (hσ:∀ x, σ (o.i x)=incl (S.e x))
    (hp:p%8=7) (hfans:Fans π) (hu:∀x:A,IsUnit x→x=1∨x= -1)
    (hc:(tame N).toList.prod^2 ∣ N) :
    ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n →
      ∀(D:Fibre S.e o (n+1))(R:Reps A N q)(ιc:AA→+*ℂ)
        (τ:ℕ→Disk A (n+1)≃Disk A (n+1)), Acts D π R τ →
        (∀ j, read ιc M m (D.genuine π R (twin n j))= -read ιc M m (D.genuine π R j)) ∧
        ∀ j, ‖onDisk τ (Return.picked σ ∘ D.genuine π R) j (tree (tame N).toList) -
          Tube.tag (σ.comp ιc) (δ:K₂) (read ιc M m (D.genuine π R j))‖≤2/3 := by
  have h2 := support 2 Nat.prime_two (bad_even m)
  obtain ⟨r,hr⟩ := (overs o S _).mp (settle (o:=o) (S:=S) E hN support (sample_small s) he hd hδ h hσ hp hfans hc)
  obtain ⟨b,hb⟩ := chart_safe o M hN (Filter.Eventually.mono h fun _ h => h.1)
  obtain ⟨hpM,_⟩ := param_at_infty E he hN (allow_zero N) hd h
  refine ⟨max r b,fun n hn D R ιc τ ha => ?_⟩
  have hS : Safe D N M := by
    intro I u z hi hz
    exact hb (((le_max_right r b).trans hn).trans (Nat.le_succ n)) hi hz
  refine ⟨exact_odd s.gates.1.ne' s.gates.2.1.ne hpM hS h2 hp hfans ιc R,?_⟩
  intro j
  obtain ⟨y,v,hF⟩ := fits D (J:=R.rep j.1) hp h2 (R.hN _) hfans j.2
  let z : ℍ := ⟨_,upper hF.pos⟩
  have hz : o.i y=o.i (2*v)*(z:ℂ) := (mul_div_cancel₀ _ (det_ne hF.pos)).symm
  have hv := hr n ((le_max_left _ _).trans hn) D _ _ y v z (R.hN _) hF hz
  have ht := Fits.tag s.gates.1.ne' s.gates.2.1.ne hpM hS h2 hp hF hz ιc σ (δ:K₂)
  rw [←actual_tree σ hc ha h2 hu hF hz hv.1,ht,norm_sub_rev]
  simpa only [scalar,map_div₀,map_neg,map_ratCast] using hv.2

theorem primitive_group (hN:1<N) (support:supports m N) (s:Sample K ε m)
    (he:WP.lam L α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (h:Match E M m δ N) (S:DyadicAt p π) (o:Oriented A f)
    (hp:p%8=7) (hfans:Fans π) (hu:∀x:A,IsUnit x→x=1∨x= -1)
    (hc:(tame N).toList.prod^2 ∣ N) :
    ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n →
      ∀(D:Fibre S.e o (n+2))(R:Reps A N q)(ιc:AA→+*ℂ)
        (τ:ℕ→Disk A (n+2)≃Disk A (n+2)), Acts D π R τ →
        ∀ (a:ClassGroup A→ℤ_[2]) (b:ℕ→ℤ_[2]), (∀r∈tame N,b r≠0) →
        (∀ r∈tame N, ∀ d, coord a (τ r d)=coord a d + red (n+2) (b r)) →
        charge b (tame N).toList<2^n →
        ∀(F:Type)[Field F][CharZero F](θ:AddChar (ZMod (2^(n+2))) F),θ.IsPrimitive →
          ∑ v, θ (coord a v) ⊗ₜ[ℤ] read ιc M m (D.genuine π R v) ≠ 0 := by
  obtain ⟨σ,hσ⟩ := Tate.place S o
  obtain ⟨k,hk⟩ := read_odd (o:=o) (S:=S) (q:=q) E hN support s he hd hδ h hσ hp hfans hu hc
  refine ⟨k,?_⟩
  intro n hn D R ιc τ ha a b hb ht hcharge F iF iF' θ hθ
  obtain ⟨hhalf,hread⟩ := hk (n+1) (hn.trans (Nat.le_succ _)) D R ιc τ ha
  have heδ : ‖(δ:K₂)‖=‖(δ:ℚ_[2])‖ := by
    have hv : ‖algebraMap ℚ_[2] K₂ (δ:ℚ_[2])‖ = ‖(δ:ℚ_[2])‖ :=
      PadicComplex.norm_extends' 2 (δ:ℚ_[2])
    rwa [map_ratCast] at hv
  have hw := Tube.strong_witness a S o hσ R hp hu s support D ιc hb ht hcharge (read ιc M m)
    (Rat.cast_ne_zero.mpr hd) (heδ.trans_le hδ) hhalf hread
  exact of_fibre hθ a (read ιc M m ∘ D.genuine π R) hw

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
