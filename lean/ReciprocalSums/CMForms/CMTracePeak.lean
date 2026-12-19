import ReciprocalSums.CMForms.CMReading

/-! Projecting one actual elliptic point through the full
finite deck quotient. A nonzero primitive transfer is equivalent to
a non-torsion difference of two opposite *geometric* fibre sums.
The assertion is simultaneous for all characteristic-zero coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

open scoped TensorProduct
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
variable {K:Type} [CommGroup K] [Fintype K] {Δ:Distribution χ K}
  {G:Type} [Field G] [CharZero G] {X:Geom m}
  {w:K→*Cyc (n+1)} {θ:AddChar (ZMod (2^(n+1))) G}

def chunk (Δ:Distribution χ K) (w:K→*Cyc n) (X:Geom m)
    (s:ZMod (2^n)) : Geom m :=
  ∑j:K,if (w j).toAdd=s then move m (Δ.lift j) X else 0

omit [CharZero G] in
theorem collect (Δ:Distribution χ K) (w:K→*Cyc n) (X:Geom m)
    (θ:AddChar (ZMod (2^n)) G) :
    normPoint Δ w θ X=∑s:ZMod (2^n), θ s ⊗ₜ[ℤ] chunk Δ w X s := by
  unfold normPoint chunk
  simp_rw [TensorProduct.tmul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [Finset.sum_eq_single (w j).toAdd]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

omit [CharZero G] in
theorem twice (ht:θ.IsPrimitive) (Δ:Distribution χ K) (w:K→*Cyc (n+1)) (X:Geom m) :
    (2:G) • normPoint Δ w θ X =
      ∑s:ZMod (2^(n+1)), θ s ⊗ₜ[ℤ] (chunk Δ w X s-chunk Δ w X (s+2^n)) := by
  rw [collect,two_smul]
  simp only [TensorProduct.tmul_sub,Finset.sum_sub_distrib]
  rw [sub_eq_add_neg,add_right_inj,←Finset.sum_neg_distrib]
  calc
    _ = ∑s:ZMod (2^(n+1)), θ (s+2^n) ⊗ₜ[ℤ] chunk Δ w X (s+2^n) :=
      (Equiv.sum_comp (Equiv.addRight (2^n)) (fun t=>θ t ⊗ₜ[ℤ] chunk Δ w X t)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun s _=>?_
      rw [AddChar.map_add_eq_mul,half_neg ht,mul_neg_one,TensorProduct.neg_tmul]

theorem infinite_slice (ht:θ.IsPrimitive) (h:normPoint Δ w θ X≠0) :
    ∃s:ZMod (2^(n+1)),¬IsOfFinAddOrder (chunk Δ w X s-chunk Δ w X (s+2^n)) := by
  by_contra! hh
  apply smul_ne_zero (by norm_num : (2:G)≠0) h
  rw [twice ht]
  refine Finset.sum_eq_zero fun s _=>?_
  obtain ⟨d,hd,he⟩ := (hh s).exists_nsmul_eq_zero
  refine (smul_eq_zero.mp (show (d:G) •
      (θ s ⊗ₜ[ℤ] (chunk Δ w X s-chunk Δ w X (s+2^n))) = 0 from ?_)).resolve_left
      (by exact_mod_cast hd.ne')
  rw [Nat.cast_smul_eq_nsmul,←TensorProduct.tmul_smul,he,TensorProduct.tmul_zero]

theorem detect_slice (ht:θ.IsPrimitive) {s:ZMod (2^(n+1))}
    (hs:¬IsOfFinAddOrder (chunk Δ w X s-chunk Δ w X (s+2^n))) :
    normPoint Δ w θ X≠0 := by
  obtain ⟨L,hL⟩ := selector_at ht
  let R : G→ₗ[ℤ]ℚ :=
    (L.comp (LinearMap.mul ℚ G (θ (-s)))).restrictScalars ℤ
  let Φ : G ⊗[ℤ] Geom m →ₗ[ℤ] ℚ ⊗[ℤ] Geom m :=
    TensorProduct.map R (LinearMap.id : Geom m →ₗ[ℤ] Geom m)
  let Y := chunk Δ w X
  have hp (t:ZMod (2^(n+1))) :
      Φ (θ t ⊗ₜ[ℤ] Y t)=(1:ℚ) ⊗ₜ[ℤ] ((if t=s then Y t else 0) -
        (if t=s+2^n then Y t else 0)) := by
    change L (θ (-s) * θ t) ⊗ₜ[ℤ] Y t=_
    have hz : -s+t=0 ↔ t=s := by rw [add_comm (-s) t,←sub_eq_add_neg,sub_eq_zero]
    have hd : -s+t=2^n ↔ t=s+2^n := by
      rw [show -s+t=t-s by abel,sub_eq_iff_eq_add,add_comm _ s]
    rw [←AddChar.map_add_eq_mul,hL,if_congr hz rfl rfl,if_congr hd rfl rfl,
      TensorProduct.sub_tmul,TensorProduct.tmul_sub]
    split_ifs <;> simp
  intro h
  rw [collect] at h
  change (∑t:ZMod (2^(n+1)),θ t ⊗ₜ[ℤ] Y t)=0 at h
  have he := congrArg Φ h
  rw [map_sum,map_zero] at he
  change ∑t:ZMod (2^(n+1)),Φ (θ t ⊗ₜ[ℤ] Y t)=0 at he
  simp_rw [hp] at he
  rw [←TensorProduct.tmul_sum,Finset.sum_sub_distrib] at he
  apply rat_nonzero hs
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Y] using he

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! Geometric, sign-sensitive anticyclotomic points. On the
old face the arbitrary deck representatives differ by elements fixing X.
This coherence is not asserted on any face involving new inert primes. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

open scoped TensorProduct
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
variable {K:Type} [CommGroup K] [Fintype K] {Δ:Distribution χ K}
  {G:Type} [Field G] [CharZero G] {X:Geom m}
  {w:K→*Cyc (n+1)} {θ:AddChar (ZMod (2^(n+1))) G}

variable {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}

omit [Fintype K] in
theorem spot (h:∀g∈Δ.π.ker,move m g X=X) (g:cutGroup χ) (j:K) :
    move m g (move m (Δ.lift j) X)=move m (Δ.lift (Δ.π g*j)) X := by
  let u := Δ.lift (Δ.π g*j)
  have hk : u⁻¹*(g*Δ.lift j)∈Δ.π.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,Δ.section_eq,Δ.section_eq,inv_mul_cancel]
  calc
    _ = move m (g*Δ.lift j) X := (move_mul _ _ _).symm
    _ = move m (u*(u⁻¹*(g*Δ.lift j))) X := by rw [mul_inv_cancel_left]
    _ = _ := by rw [move_mul,h _ hk]

theorem drift (h:∀g∈Δ.π.ker,move m g X=X) (w:K→*Cyc n)
    (g:cutGroup χ) (s:ZMod (2^n)) :
    move m g (chunk Δ w X s)=chunk Δ w X ((w (Δ.π g)).toAdd+s) := by
  unfold chunk
  rw [map_sum,←Equiv.sum_comp (Equiv.mulLeft (Δ.π g))
      (fun j:K=>if (w j).toAdd=(w (Δ.π g)).toAdd+s then move m (Δ.lift j) X else 0)]
  refine Finset.sum_congr rfl fun j _=>?_
  change move m g (if (w j).toAdd=s then move m (Δ.lift j) X else 0)=
    if (w (Δ.π g*j)).toAdd=(w (Δ.π g)).toAdd+s then move m (Δ.lift (Δ.π g*j)) X else 0
  rw [map_mul,show (w (Δ.π g)*w j).toAdd=(w (Δ.π g)).toAdd+(w j).toAdd from rfl]
  simp only [add_right_inj]
  split_ifs
  · exact spot h g j
  · exact map_zero _

theorem scale_cancel (hk:k≤n) (x:ℤ_[2]) :
    red n ((2:ℤ_[2])^k*x)=0 ↔ red (n-k) x=0 := by
  unfold red
  rw [←RingHom.mem_ker,←RingHom.mem_ker,PadicInt.ker_toZModPow,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  push_cast
  rw [show (2:ℤ_[2])^n=2^k*2^(n-k) by rw [←pow_add,Nat.add_sub_of_le hk]]
  exact mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num : (2:ℤ_[2])≠0))

omit [Fintype K] in
theorem cyclic_kernel {w:K→*Cyc n}
    (hw:∀g:cutGroup χ,(w (Δ.π g)).toAdd=red n (2^k*(ψ g).toAdd)) (hk:k≤n) :
    (w.comp Δ.π).ker=(project ψ (n-k)).ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply,
      ←Multiplicative.toAdd.injective.eq_iff,hw]
  change red n ((2:ℤ_[2])^k*(ψ g).toAdd)=0 ↔
    Multiplicative.ofAdd (red (n-k) (ψ g).toAdd)=1
  rw [scale_cancel hk]
  exact Multiplicative.ofAdd.injective.eq_iff.symm

/-- The chosen point is rational over the exact finite cyclic layer.
The same exponent k is used here, not one chosen separately at each n. -/
theorem peak (hf:∀g∈Δ.π.ker,move m g X=X)
    (hw:∀g:cutGroup χ,(w (Δ.π g)).toAdd=red (n+1) (2^k*(ψ g).toAdd))
    (hk:k≤n) (hp:Function.Surjective ψ) (ht:θ.IsPrimitive)
    (hne:normPoint Δ w θ X≠0) :
    ∃s:ZMod (2^(n+1)),
      (∀g∈(project ψ (n+1-k)).ker,move m g (chunk Δ w X s)=chunk Δ w X s) ∧
      (∀g:cutGroup χ,(ψ g).toAdd=2^(n-k) →
        ¬IsOfFinAddOrder (chunk Δ w X s - move m g (chunk Δ w X s))) ∧
      ¬IsOfFinAddOrder (chunk Δ w X s) ∧
      ∀(R:Type)[Field R][CharZero R](ξ:AddChar (ZMod (2^(n+1))) R),
        ξ.IsPrimitive → normPoint Δ w ξ X≠0 := by
  obtain ⟨s,hs⟩ := infinite_slice ht hne
  have hh (g:cutGroup χ) (hg:(ψ g).toAdd=2^(n-k)) :
      ¬IsOfFinAddOrder (chunk Δ w X s - move m g (chunk Δ w X s)) := by
    rw [drift hf,hw,hg,←pow_add,Nat.add_sub_of_le hk,map_pow,map_ofNat,add_comm (2^n)]
    exact hs
  refine ⟨s,?_,hh,?_,fun _ _ _ _ hξ=>detect_slice hξ hs⟩
  · intro g hg
    rw [←cyclic_kernel hw (by omega),MonoidHom.mem_ker,MonoidHom.comp_apply] at hg
    rw [drift hf,hg,show (1:Cyc (n+1)).toAdd=0 from rfl,zero_add]
  · obtain ⟨g,hg⟩ := hp (Multiplicative.ofAdd (2^(n-k)))
    intro h
    obtain ⟨a,ha,h₀⟩ := h.exists_nsmul_eq_zero
    apply hh g (by rw [hg];rfl)
    exact (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨a,ha,by rw [smul_sub,←map_nsmul,h₀,map_zero,sub_zero]⟩)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
