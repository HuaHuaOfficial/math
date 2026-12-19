import ReciprocalSums.CMForms.CMActualCube
import ReciprocalSums.DyadicPlaces.Fields
import ReciprocalSums.CMForms.CMArithmetic

/-! On an actual CM disk, use the joint geometric kernel of
the two j-coordinates to produce one finite anticyclotomic deck group,
one threshold before any primes are picked, and one axis for each label.
The coefficient d and Uniform concern the same elliptic reading throughout. -/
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


open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule Filter
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
variable {ι:Type} {K:Type} [CommGroup K] {Δ:Distribution χ K}
  {τ:Γ ℚ} {U:Axes (Geom m)} {B B₀ a:ℕ} {d:ℤ}
  [IsDedekindDomain A] [CharZero A] [Fact r.Prime] [NeZero N]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A]

omit [NeZero N] [Fact r.Prime] [CharZero A]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] in
theorem disk_index {e:A→+*ℤ_[2]} (D:Fibre e o n) (P:Reps A N q) (j:Disk A n) :
    ∃k:ℕ, 0<k ∧ Contains (D.orbit (P.rep j.1).val j.2) k := by
  let I := P.rep j.1
  refine ⟨2^(n+2)*Ideal.absNorm I.val,
    Nat.mul_pos (by positivity) (Ideal.absNorm_pos_of_nonZeroDivisors I),?_⟩
  intro x
  rw [Nat.cast_mul,mul_assoc]
  exact D.conductor_mem (I.val.mul_mem_right x (Ideal.absNorm_mem I.val)) j.2

theorem reflects (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hτ:χ τ= -1) (ht:τ^2=1) (D:Fibre δ.e o n) (P:Reps A N q)
    (hker:Δ.π.ker=joint χ (fun i=>liftJ ιc (D.genuine π P i))) :
    ∀x:cutGroup χ, Δ.π x * Δ.π (reflect χ τ x)=1 := by
  intro x
  rw [mul_comm,←map_mul,←square_ident ht,←MonoidHom.mem_ker,hker]
  intro i
  obtain ⟨k,hk,hH⟩ := disk_index D P i
  have hs : χ (τ*x.val)= -1 := by rw [map_mul,show χ x.val=1 from x.property,mul_one,hτ]
  exact Ray.square_pair o δ ho hχ ιc hk hH hs

theorem at_label (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hd:2∣N) (hf:Fans π) (D:Fibre δ.e o (n+1)) (P:Reps A N q)
    (hker:Δ.π.ker=joint χ (fun i=>liftJ ιc (D.genuine π P i)))
    (hT:∀i:ClassGroup A,∀u:Tate.U (n+1),
      Transit o π ιc χ (n+1) B (D.orbit (P.rep i).val u))
    (hU:Uniform o ιc M m d (n+1) B₀)
    (j:Disk A (n+1)) :
    ∃y:A, let H := D.orbit (P.rep j.1).val j.2
          y∈H ∧ ∀{ι:Type} {a:ℕ} (v:ι→Derivative.Place χ),
            (∀i,Active m r N (max B B₀) (v i)) →
            Function.Injective (fun i=>(v i).q) →
            (∀i,∃b,Counted U χ τ r a b (v i).q (v i).frob) →
            Cube U τ r a Δ v (source o π ιc M m d H y v) := by
  obtain ⟨k,hk,hH⟩ := disk_index D P j
  obtain ⟨y,w,hf'⟩ := fits D (J:=P.rep j.1) ho hd (P.hN j.1) hf j.2
  refine ⟨y,hf'.H.first,?_⟩
  intro ι a v hv hs hc
  have hq (i:ι) : Quiet Δ (v i).q := by
    let _ : Fact (v i).q.Prime := ⟨(hv i).prime⟩
    exact deck_quiet (n:=n+1)
      (fun j:Disk A (n+1)=>D.orbit (P.rep j.1).val j.2) hker
      (fun j=>(hT j.1 j.2).base) ((le_max_left _ _).trans_lt (hv i).large) (hv i).cop
  exact (hT j.1 j.2).cube (le_max_left _ _) hv hs (Primitive.basis hf'.H hf'.pos)
    hH hk δ ho hχ (fun g hg=>by rw [hker] at hg; exact hg j) hc hq hU (le_max_right _ _)

theorem plate (o:Oriented A F) (δ:DyadicAt r π) (ho:r%8=7)
    (hχ:Cuts (-(r:ℚ)) χ) (hτ:χ τ= -1) (ht:τ^2=1) (U:Axes (Geom m))
    (hd:2∣N) (hf:Fans π) (D:Fibre δ.e o (n+1)) (P:Reps A N q)
    (hU:Uniform o ιc M m d (n+1) B₀) :
    ∃(K:Type) (_:CommGroup K) (_:Fintype K) (Δ:Distribution χ K),
      Δ.π.ker=joint χ (fun i=>liftJ ιc (D.genuine π P i)) ∧
      (∀x:cutGroup χ, Δ.π x * Δ.π (reflect χ τ x)=1) ∧
      ∃B:ℕ,∀j:Disk A (n+1), ∃y:A, let H := D.orbit (P.rep j.1).val j.2
        y∈H ∧ ∀{ι:Type} {a:ℕ} (v:ι→Derivative.Place χ),
          (∀i,Active m r N B (v i)) → Function.Injective (fun i=>(v i).q) →
          (∀i,∃b,Counted U χ τ r a b (v i).q (v i).frob) →
          Cube U τ r a Δ v (source o π ιc M m d H y v) := by
  obtain ⟨K,hK,hF,Δ,hker⟩ := deck χ _ (derived_both o δ ho hχ ιc D P)
  obtain ⟨B,hT⟩ := (transits o δ ho hχ hd hf ιc D P).exists
  exact ⟨K,hK,hF,Δ,hker,reflects δ ho hχ hτ ht D P hker,max B B₀,
    at_label (τ:=τ) (U:=U) δ ho hχ hd hf D P hker hT hU⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! Descending the *actual* anticyclotomic shift through
the finite joint j-kernel. The projection for a single geometric label
is extracted from the whole-disk eigenvector, without assuming that
the Galois action is transitive or regular on the disk. -/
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
variable {K:Type} [CommGroup K] {Δ:Distribution χ K}
  {G:Type} [Field G] [CharZero G] {I:Type} [Fintype I]

/-- The integer on every deck element is well-defined modulo 2^n.
No freeness of the label action is needed, only one identifiable head. -/
theorem deck_character [IsDedekindDomain A] [CharZero A] [Fact r.Prime] [NeZero N]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A]
    (δ:DyadicAt r π) (ho:r%8=7) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (D:Fibre δ.e o n) (P:Reps A N q)
    (hker:Δ.π.ker=joint χ (fun i=>liftJ ιc (D.genuine π P i)))
    {a:ClassGroup A→ℤ_[2]} (ha:Labels (e:=δ.e) (o:=o) P a)
    {b:cutGroup χ→ℤ_[2]} (hl:∀g,Ray.Law ιc o δ.e π P a g (b g)) :
    ∃w:K→*Cyc n,∀g:cutGroup χ,(w (Δ.π g)).toAdd=red n (b g) := by
  let f (j:K) := red n (b (Δ.lift j))
  have hh (g:cutGroup χ) : f (Δ.π g) = red n (b g) := by
    let t := Δ.lift (Δ.π g)
    have hkt : t⁻¹*g∈joint χ (fun i=>liftJ ιc (D.genuine π P i)) := by
      rw [←hker,MonoidHom.mem_ker,map_mul,map_inv,show Δ.π t=Δ.π g from
        Δ.section_eq _,inv_mul_cancel]
    apply (hl t).identify (hl g) δ ho hd hu ha D (1,1)
    exact (t.val.symm_apply_eq.mp (congrFun (hkt (1,1)) 0)).symm
  have add (j k:K) : f (j*k)=f j+f k := by
    have he : Δ.π (Δ.lift j * Δ.lift k)=j*k := by
      rw [map_mul,Δ.section_eq,Δ.section_eq]
    rw [←he,hh]
    have ht := (hl _).unique ((hl (Δ.lift j)).comp (hl (Δ.lift k))) δ ho hd hu ha
    rw [ht,map_add]
  have zero : f 1=0 := by
    have ht := add 1 1
    rw [mul_one] at ht
    exact (add_eq_left.mp ht.symm)
  exact ⟨⟨⟨fun j=>Multiplicative.ofAdd (f j),congrArg Multiplicative.ofAdd zero⟩,
    fun j k=>congrArg Multiplicative.ofAdd (add j k)⟩,hh⟩

variable [Fintype K]
/-- The actual characteristic-zero transfer of a *point*, not its Kummer
image. -/
def normPoint (Δ:Distribution χ K) (w:K→*Cyc n)
    (θ:AddChar (ZMod (2^n)) G) (X:Geom m) : G ⊗[ℤ] Geom m :=
  ∑ j:K,θ (w j).toAdd ⊗ₜ[ℤ] move m (Δ.lift j) X

omit [CharZero G] in
theorem norm_zsmul (Δ:Distribution χ K) (w:K→*Cyc n)
    (θ:AddChar (ZMod (2^n)) G) (X:Geom m) (d:ℤ) :
    normPoint Δ w θ (d • X) = d • normPoint Δ w θ X := by
  unfold normPoint
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [map_zsmul,TensorProduct.tmul_smul]

omit [CharZero G] in
theorem rearrange (Δ:Distribution χ K) (w:K→*Cyc n)
    (θ:AddChar (ZMod (2^n)) G) (i:I→ZMod (2^n)) (Y:I→Geom m) :
    (∑ t:I, θ (i t) • normPoint Δ w θ (Y t)) =
      ∑j:K, θ (w j).toAdd • Ray.onTensor G m (Δ.lift j) (Ray.sum θ i Y) := by
  simp only [normPoint,Ray.sum,map_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun t _=>?_
  change θ (i t) • (θ (w j).toAdd ⊗ₜ[ℤ] move m (Δ.lift j) (Y t))=
    θ (w j).toAdd • (θ (i t) ⊗ₜ[ℤ] move m (Δ.lift j) (Y t))
  rw [TensorProduct.smul_tmul',TensorProduct.smul_tmul',smul_eq_mul,smul_eq_mul,mul_comm]

theorem single (Δ:Distribution χ K) (w:K→*Cyc n)
    (θ:AddChar (ZMod (2^n)) G) (i:I→ZMod (2^n)) (Y:I→Geom m)
    {b:cutGroup χ→ℤ_[2]} (hw:∀g:cutGroup χ,(w (Δ.π g)).toAdd=red n (b g))
    (hv:Ray.sum θ i Y≠0)
    (he:∀g:cutGroup χ,Ray.onTensor G m g (Ray.sum θ i Y)=
      θ (-(red n (b g))) • Ray.sum θ i Y) {d:ℤ} (hd:d≠0) :
    ∃t:I,normPoint Δ w θ (d • Y t)≠0 := by
  by_contra! h
  have hz (t:I) : normPoint Δ w θ (Y t)=0 := by
    have h' := h t
    rw [norm_zsmul,←Int.cast_smul_eq_zsmul G] at h'
    exact (smul_eq_zero.mp h').resolve_left (by exact_mod_cast hd)
  have h' := rearrange Δ w θ i Y
  have h₀ (j:K) : θ (w j).toAdd • Ray.onTensor G m (Δ.lift j) (Ray.sum θ i Y)=
      Ray.sum θ i Y := by
    rw [he,←hw,Δ.section_eq,←mul_smul,←AddChar.map_add_eq_mul,add_neg_cancel,
      AddChar.map_zero_eq_one,one_smul]
  simp only [hz,smul_zero,Finset.sum_const_zero,h₀,Finset.sum_const,Finset.card_univ,
    ←Nat.cast_smul_eq_nsmul G] at h'
  exact (smul_ne_zero (by exact_mod_cast (Fintype.card_pos (α:=K)).ne' :
    (Fintype.card K:G)≠0) hv) h'.symm

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
