import DotsCMSeparation
import ReceiverTateFinite
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! CP354. An honest rational linear selector on the coefficient field.
No assumption about the existence of a Galois orbit of the point
labels. Its sign on the two halves is fixed by the cyclotomic polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Module AstraSelmer G5.AstraFrob
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical TensorProduct
variable {F G : Type} [Field F] [CharZero F] [AddCommGroup G] {n:ℕ}
   {θ : AddChar (ZMod (2^(n+1))) F}

theorem selector {e:ℕ} (he:0<e) (w:Fin e→F) (hw:LinearIndependent ℚ w) :
    ∃ L:F→ₗ[ℚ]ℚ, ∀ i:Fin e,L (w i)=if i.val=0 then 1 else 0 := by
  let s := hw.linearIndepOn_id
  let B := Basis.extend s
  let j : Fin e → s.extend (Set.subset_univ _) :=
    fun i => ⟨w i,Basis.subset_extend s (Set.mem_range_self i)⟩
  let d : Fin e := ⟨0,he⟩
  have hi : Function.Injective j :=
    fun a b h => hw.injective (congrArg Subtype.val h)
  refine ⟨B.coord (j d),fun i => ?_⟩
  have H : B (j i)=w i := Basis.extend_apply_self s (j i)
  rw [←H,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  simp [hi.eq_iff,Fin.ext_iff,d]

omit [CharZero F] in
theorem root_character (h:θ.IsPrimitive) : IsPrimitiveRoot (θ 1) (2^(n+1)) := by
  have ht (k:ℕ) : (θ 1)^k=1 ↔ 2^(n+1)∣k := by
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,
      AddChar.IsPrimitive.zmod_char_eq_one_iff _ h,CharP.cast_eq_zero_iff _ (2^(n+1))]
  exact ⟨(ht _).mpr (dvd_refl _),fun k => (ht k).mp⟩


theorem height_ne (n:ℕ) : (2:ZMod (2^(n+1)))^n≠0 := by
  have hn := Half.flip_half n
  rw [←hn]
  exact flip_digit (by omega)

theorem half_zero (n:ℕ) : (2:ZMod (2^(n+1)))^n+2^n=0 := by
  rw [←Half.flip_half,←Dyadic.digit_mul,flip_sq]
  exact (Dyadic.digit_kernel _ _).mpr (.inl rfl)

omit [CharZero F] in
theorem half_neg (h:θ.IsPrimitive) : θ (2^n) = -1 := by
  have h₀ : θ (2^n)^2=1 := by
    rw [sq,←AddChar.map_add_eq_mul,half_zero,AddChar.map_zero_eq_one]
  exact (sq_eq_one_iff.mp h₀).resolve_left (mt (h.zmod_char_eq_one_iff _ _).mp (height_ne _))

theorem selector_at (h:θ.IsPrimitive) :
    ∃ L:F→ₗ[ℚ]ℚ, ∀ a:ZMod (2^(n+1)),
       L (θ a)=(if a=0 then 1 else 0) - (if a=2^n then 1 else 0) := by
  have hd : (minpoly ℚ (θ 1)).natDegree = 2^n := by
    rw [←Polynomial.cyclotomic_eq_minpoly_rat (root_character h) (by positivity),
      Polynomial.natDegree_cyclotomic,Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  have ha := linearIndependent_pow (K:=ℚ) (θ 1)
  rw [hd] at ha
  obtain ⟨L,hL⟩ := selector (by positivity : 0<(2:ℕ)^n) _ ha
  have hlo (a:ZMod (2^(n+1))) (hlt:a.val<2^n) :
      L (θ a)=(if a=0 then 1 else 0) ∧ a≠2^n := by
    have ht := hL ⟨a.val,hlt⟩
    change L ((θ 1)^a.val)=(if a.val=0 then 1 else 0) at ht
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at ht
    simp only [ZMod.val_eq_zero] at ht
    refine ⟨ht,fun eq => ?_⟩
    have he : a=((2^n:ℕ):ZMod (2^(n+1))) := by simpa using eq
    rw [he,ZMod.val_natCast_of_lt (pow_lt_pow_right₀ (by decide : (1:ℕ)<2)
       (Nat.lt_succ_self n))] at hlt
    exact lt_irrefl _ hlt
  refine ⟨L,fun a => ?_⟩
  by_cases hl : a.val<2^n
  · obtain ⟨ht,he⟩ := hlo a hl
    simp only [ht,he,ite_false,sub_zero]
  have hv : a.val<2^n*2 := lt_of_lt_of_eq a.val_lt (pow_succ _ _)
  let y : ZMod (2^(n+1)) := ((a.val-2^n:ℕ):ZMod (2^(n+1)))
  have hy : y.val<2^n := by
    unfold y; rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le a.val (2^n)) a.val_lt)];omega
  have hh : a=y+2^n := by
    unfold y;rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel,ZMod.natCast_zmod_val]
  obtain ⟨ht,he⟩ := hlo y hy
  have ha0 : a≠0 := fun h₀ => hl (by rw [h₀,ZMod.val_zero];positivity)
  have hu : a=2^n ↔ y=0 := by rw [hh,add_eq_right]
  simp only [ha0,hu,ite_false]
  rw [hh,AddChar.map_add_eq_mul,half_neg h,
      mul_neg_one,map_neg,ht,zero_sub]


/-! CP355. For a single, arbitrarily selected class, detect the two
specified opposite signs. A complex scalar change in the coefficient
field does not act on the given geometric points. -/

theorem rat_nonzero {x:G} (hx : ¬ IsOfFinAddOrder x) :
    (1:ℚ) ⊗ₜ[ℤ] x ≠ 0 := by
  let f : ℤ →ₗ[ℤ] G := LinearMap.toSpanSingleton ℤ G x
  have hf : Function.Injective f := injective_zsmul_iff_not_isOfFinAddOrder.mpr hx
  have hinj := Flat.lTensor_preserves_injective_linearMap (M:=ℚ) f hf
  intro he
  have h : (1:ℚ) ⊗ₜ[ℤ] (1:ℤ) = 0 := by
    apply hinj
    rw [map_zero,LinearMap.lTensor_tmul]
    simpa [f] using he
  apply one_ne_zero (α:=ℚ)
  simpa using congrArg (TensorProduct.rid ℤ ℚ) h

/-- Exactly the full (not deleted) class-fibre output produced by
Tube.witness, with no need for an orbit action or independent labels. -/
theorem of_fibre {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {m : ℚ} (h:θ.IsPrimitive) (a:ClassGroup A → ℤ_[2]) (Y : Disk A (n+1) → Geom m)
    (hs : ∃ t, ∀ k : ℕ, 0<k →
      k • (QSeries.Jet.fibrePoint a Y t - QSeries.Jet.fibrePoint a Y (t+2^n)) ≠ 0) :
    ∑ v, θ (coord a v) ⊗ₜ[ℤ] Y v ≠ 0 := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨L,hL⟩ := selector_at h
  let R : F →ₗ[ℤ] ℚ := (L.comp (LinearMap.mul ℚ F (θ (-t)))).restrictScalars ℤ
  let P : F ⊗[ℤ] Geom m →ₗ[ℤ] ℚ ⊗[ℤ] Geom m :=
    TensorProduct.map R (LinearMap.id : Geom m →ₗ[ℤ] Geom m)
  have hp (v:Disk A (n+1)) :
      P ((θ (coord a v)) ⊗ₜ[ℤ] Y v) =
        (1:ℚ) ⊗ₜ[ℤ] ((if coord a v=t then Y v else 0)-
            (if coord a v=t+2^n then Y v else 0)) := by
    change (L (θ (-t)*θ (coord a v))) ⊗ₜ[ℤ] Y v = _
    have h₀ : -t+coord a v=0 ↔ coord a v=t := by
      rw [add_comm (-t) (coord a v),←sub_eq_add_neg,sub_eq_zero]
    have h₁ : -t+coord a v=2^n ↔ coord a v=t+2^n := by
      rw [add_comm (-t) (coord a v),←sub_eq_add_neg,sub_eq_iff_eq_add,add_comm (2^n) t]
    rw [←AddChar.map_add_eq_mul,hL,if_congr h₀ rfl rfl,if_congr h₁ rfl rfl,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    split_ifs <;> simp
  have he : ¬ IsOfFinAddOrder (QSeries.Jet.fibrePoint a Y t -
        QSeries.Jet.fibrePoint a Y (t+2^n)) := by
    intro hf
    obtain ⟨k,hk,h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hf
    exact ht k hk h0
  intro h0
  have hx := congrArg P h0
  rw [map_zero,map_sum] at hx
  simp_rw [hp] at hx
  rw [←TensorProduct.tmul_sum, Finset.sum_sub_distrib] at hx
  exact rat_nonzero he hx

theorem sum_at (u : U (n+1)) (Y : U (n+1) → G) :
    (∑ t, if Dyadic.digit (n+1) t=Dyadic.digit (n+1) u then Y t else 0) = Y u + Y (-u) := by
  have hx (t : U (n+1)) : (if Dyadic.digit (n+1) t=Dyadic.digit (n+1) u then Y t else 0) =
      (if t=u then Y t else 0)+(if t= -u then Y t else 0) := by
    simp only [digit_fibre]
    by_cases h : t=u
    · subst t;simp [no_sign_fixed]
    simp [h]
  simp_rw [hx]
  rw [Finset.sum_add_distrib]
  simp

/-- Any primitive vertical character sees a nonzero sum of the two
label representatives provided their point sum has infinite order.
No action of an ideal class group on the curve is assumed. -/
theorem fundamental (h:θ.IsPrimitive) (r : ZMod (2^(n+1)))
    (Y:U (n+1) → G) (u:U (n+1)) (hu:¬IsOfFinAddOrder (Y u+Y (-u)))
    (hy:∀v,Y (Tate.flip (n+1)*v)= -Y v) :
    ∑ v, (θ (r-Dyadic.digit (n+1) v)) ⊗ₜ[ℤ] Y v ≠ 0 := by
  obtain ⟨L,hL⟩ := selector_at h
  let d := Dyadic.digit (n+1)
  let R : F →ₗ[ℤ] ℚ :=
    (L.comp (LinearMap.mul ℚ F (θ (d u-r)))).restrictScalars ℤ
  let P : F ⊗[ℤ] G →ₗ[ℤ] ℚ ⊗[ℤ] G := TensorProduct.map R (LinearMap.id : G→ₗ[ℤ]G)
  have hp (v:U (n+1)) :
      P ((θ (r-d v)) ⊗ₜ[ℤ] Y v) =
        (1:ℚ) ⊗ₜ[ℤ] ((if d v=d u then Y v else 0)-
            (if d v=d (Tate.flip (n+1)*u) then Y v else 0)) := by
    change (L (θ (d u-r)*θ (r-d v))) ⊗ₜ[ℤ] Y v = _
    have hf : d (Tate.flip (n+1)*u) = 2^n+d u := by
      unfold d;rw [Dyadic.digit_mul,Half.flip_half]
    have ht : d u-d v=2^n ↔ d v = 2^n+d u := by
      rw [sub_eq_iff_eq_add]
      constructor
      · intro e
        rw [e,←add_assoc,half_zero,zero_add]
      · intro e
        rw [e,←add_assoc,half_zero,zero_add]
    have h₀ : d u-d v=0 ↔ d v=d u := sub_eq_zero.trans eq_comm
    rw [←AddChar.map_add_eq_mul,show d u-r+(r-d v)=d u-d v by abel,hL,if_congr h₀ rfl rfl,
      hf,if_congr ht rfl rfl, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    split_ifs <;> simp
  intro he
  have hh := congrArg P he
  rw [map_zero,map_sum] at hh
  change ∑ v, P ((θ (r-d v)) ⊗ₜ[ℤ] Y v) = 0 at hh
  simp_rw [hp] at hh
  rw [←TensorProduct.tmul_sum, Finset.sum_sub_distrib] at hh
  unfold d at hh
  rw [sum_at u, sum_at (Tate.flip (n+1)*u), ←mul_neg, hy,hy, ←neg_add,sub_neg_eq_add,
      TensorProduct.tmul_add,←two_smul ℚ] at hh
  exact (smul_ne_zero (by norm_num : (2:ℚ)≠0) (rat_nonzero hu)) hh

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.selector_at
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.rat_nonzero
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.fundamental
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.of_fibre

/-! CP356. Pair classes, not labels, are the canonical level invariant.
Even if specific choices of inverse tame permutations do not commute
on labels, their geometric pullbacks are odd at the top involution. -/
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Velu Return Return.Landing QSeries
open AstraSelmer G5.AstraFrob DotsCurve.Good DotsCurve.TateImage
open scoped Classical nonZeroDivisors TensorProduct
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n q₀ : ℕ} {f : Form p N}
    {π : A →+* ZMod N} {m δ : ℚ} {b : ℕ → ℤ}
    {L : PeriodPair} {α β : ℂ}
    [IsDedekindDomain A] [CharZero A] [Fintype (ClassGroup A)]

theorem Align.anti {o:Oriented A f} {e:A →+* ℤ_[2]} {D:Fibre e o (n+1)} {R:Reps A N q₀}
    {j k l:Disk A (n+1)} {s : List ℕ} {τ:ℕ → Disk A (n+1) ≃ Disk A (n+1)}
    (hd : 2∣N) (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1)
    (hτ:Acts D π R τ) (Y:PairClass → Geom m) (b:ℕ→ℤ)
    (rs:List ℕ) (hs:From N rs)
    (h : Align D π R j k s) (h' : Align D π R (Jet.twin n j) l s) :
    Tube.changePoints τ b (Y ∘ D.genuine π R) rs l =
      -Tube.changePoints τ b (Y ∘ D.genuine π R) rs k := by
  induction rs generalizing s l k with
  | nil =>
    rw [Tube.changePoints,Tube.changePoints]
    simp only [Function.comp_apply,h'.point,h'.twin,h.point,h.twin]
    change Y (D.marked π (branch π s*(R.rep j.1).val) (Tate.flip (n+1)*j.2)) -
        Y (D.marked π (branch π s*(R.rep j.1).val) (Tate.flip (n+1)*(Tate.flip (n+1)*j.2))) = _
    rw [←mul_assoc (Tate.flip _) (Tate.flip _),flip_sq,one_mul,neg_sub]
  | cons r rs ih =>
    have hr := hs r List.mem_cons_self
    rw [Tube.changePoints,Tube.changePoints,ih hs.tail h h',
      ih hs.tail (h.extend hτ hd hu hr) (h'.extend hτ hd hu hr),smul_neg,smul_neg]
    abel

variable [NeZero N] [Ring.HasFiniteQuotients A] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

/-- For each class separately and every primitive vertical character,
the geometric Fourier tensor survives. No class trace, rational
specialization, or existence of a modular parametrization is asserted. -/
theorem classwise (o : Oriented A f) (S : DyadicAt p π)
    (hN : 1<N) (hd : 2∣N) (ho : p%8=7)
    (hfans : Fans π) (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1)
    (E : DotsCM.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))
    (hm : m≠0) (hl : m≠1) (hb : Allow N b)
    (hδ : δ≠0) (hp : Modular (m:=m) E N b δ) :
    ∃ M : Model, Param M m hN b (periodMap E he) ((δ:ℂ)/E.r) ∧
      ∀ {q₀:ℕ} (R:Reps A N q₀) (ιc:AA →+* ℂ), ∃ b₀:ℕ, ∀ n:ℕ, b₀≤n →
      ∀ (D:Fibre S.e o (n+1)) (τ:ℕ → Disk A (n+1) ≃ Disk A (n+1)), Acts D π R τ →
      ∀ (a:ClassGroup A→ℤ_[2]) (c:ClassGroup A) (F:Type) [Field F] [CharZero F]
        (θ : AddChar (ZMod (2^(n+1))) F), θ.IsPrimitive →
      let Y := Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) (tame N).toList
      ∑ v:U (n+1), (θ (coord a (c,v))) ⊗ₜ[ℤ] Y (c,v) ≠ 0 := by
  obtain ⟨M,hM,hT⟩ := pair_non_torsion o S hN hd ho hfans hu E he hm hl hb hδ hp
  refine ⟨M,hM,?_⟩
  intro q₀ R ιc
  obtain ⟨B,hB⟩ := hT R ιc
  refine ⟨B,?_⟩
  intro n hn D τ hτ a c F _ _ θ hθ
  let Y := Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) (tame N).toList
  refine fundamental hθ (red (n+1) (a c)) (fun v => Y (c,v)) 1
    (hB n hn D τ hτ (c,1)).2 ?_
  intro v
  have ht : From N (tame N).toList := by intro r hr;simpa using hr
  exact Align.anti hd hu hτ (read ιc M m) b (tame N).toList ht
    (Align.empty (c,v)) (Align.empty (Jet.twin n (c,v)))

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Align.anti
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.classwise
end