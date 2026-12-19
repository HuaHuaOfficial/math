import ReciprocalSums.Diophantine.SignedTorsion

/-! Actual residue place on the algebraic closure, as a valuation
subring with a ring homomorphism, obtained by restricting to ℚ(x)
for each x. No characteristic-zero field map to positive characteristic. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Good
open NumberField IsDedekindDomain ReciprocalSums.Frobenius ReciprocalSums.Selmer TateImage
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k} {x y : AA} {u v : k}

def Sp (ρ : ZI →+* k) (x : AA) (u : k) : Prop :=
  ∃ a b : ZI, ρ b≠0 ∧ algebraMap ZI AA a=algebraMap ZI AA b*x ∧ ρ a=ρ b*u

theorem Sp.integral (ρ : ZI →+* k) (a : ZI) : Sp ρ (algebraMap ZI AA a) (ρ a) :=
  ⟨a,1,by simp,by simp,by simp⟩
theorem Sp.one (ρ : ZI →+* k) : Sp ρ 1 1 := by simpa using Sp.integral ρ 1
theorem Sp.zero (ρ : ZI →+* k) : Sp ρ 0 0 := by simpa using Sp.integral ρ 0

theorem Sp.add (h : Sp ρ x u) (g : Sp ρ y v) : Sp ρ (x+y) (u+v) := by
  obtain ⟨a,b,hb,ha,h'⟩ := h
  obtain ⟨c,d,hd,hc,g'⟩ := g
  refine ⟨d*a+b*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ha,hc]
    ring
  · rw [map_add,map_mul,map_mul,map_mul,h',g']
    ring

theorem Sp.mul (h : Sp ρ x u) (g : Sp ρ y v) : Sp ρ (x*y) (u*v) := by
  obtain ⟨a,b,hb,ha,h'⟩ := h
  obtain ⟨c,d,hd,hc,g'⟩ := g
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_mul,ha,hc]
    ring
  · rw [map_mul,map_mul,h',g']
    ring

theorem Sp.neg (h : Sp ρ x u) : Sp ρ (-x) (-u) := by
  obtain ⟨a,b,hb,ha,h'⟩ := h
  exact ⟨-a,b,hb,by rw [map_neg,ha,mul_neg],by rw [map_neg,h',mul_neg]⟩

theorem Sp.unique (h : Sp ρ x u) (g : Sp ρ x v) : u=v := by
  obtain ⟨a,b,hb,ha,h'⟩ := h
  obtain ⟨c,d,hd,hc,g'⟩ := g
  have he : d*a=b*c := by
    apply RingOfIntegers.ext
    change algebraMap ZI AA _=algebraMap ZI AA _
    rw [map_mul,map_mul,ha,hc]
    ring
  have hm := congrArg ρ he
  rw [map_mul,map_mul,h',g'] at hm
  apply mul_left_cancel₀ (mul_ne_zero hb hd)
  linear_combination hm

theorem Sp.inv (h : Sp ρ x u) (hu : u≠0) : Sp ρ x⁻¹ u⁻¹ := by
  obtain ⟨a,b,hb,ha,h'⟩ := h
  have hx : x≠0 := by
    intro he
    have h₀ : a=0 := by
      apply RingOfIntegers.ext
      change algebraMap ZI AA a=algebraMap ZI AA 0
      rw [ha,he,mul_zero,map_zero]
    exact mul_ne_zero hb hu (h'.symm.trans (by rw [h₀,map_zero]))
  exact ⟨b,a,by rw [h'];exact mul_ne_zero hb hu,
    by rw [ha,mul_inv_cancel_right₀ hx],by rw [h',mul_inv_cancel_right₀ hu]⟩

def store (ρ : ZI →+* k) : Subring AA where
  carrier := {x | ∃ u, Sp ρ x u}
  zero_mem' := ⟨0,Sp.zero ρ⟩
  one_mem' := ⟨1,Sp.one ρ⟩
  add_mem' := by
    rintro _ _ ⟨u,h⟩ ⟨v,h'⟩
    exact ⟨_,h.add h'⟩
  mul_mem' := by
    rintro _ _ ⟨u,h⟩ ⟨v,h'⟩
    exact ⟨_,h.mul h'⟩
  neg_mem' := by
    rintro _ ⟨u,h⟩
    exact ⟨_,h.neg⟩

theorem mem_store : x ∈ store ρ ↔ ∃ u, Sp ρ x u := Iff.rfl

def residue (ρ : ZI →+* k) (x : store ρ) : k :=
  (mem_store.mp x.property).choose

theorem residue_spec (ρ : ZI →+* k) (x : store ρ) : Sp ρ x.val (residue ρ x) :=
  (mem_store.mp x.property).choose_spec

def drop (ρ : ZI →+* k) : store ρ →+* k where
  toFun := residue ρ
  map_zero' := (residue_spec ρ 0).unique (Sp.zero ρ)
  map_one' := (residue_spec ρ 1).unique (Sp.one ρ)
  map_mul' x y := (residue_spec ρ _).unique ((residue_spec ρ x).mul (residue_spec ρ y))
  map_add' x y := (residue_spec ρ _).unique ((residue_spec ρ x).add (residue_spec ρ y))

theorem spec (ρ : ZI →+* k) (x : store ρ) : Sp ρ x.val (drop ρ x) :=
  residue_spec ρ x

def integerMap (S : IntermediateField ℚ AA) : RingOfIntegers S →+* ZI where
  toFun x := ⟨S.val x.val,IsIntegral.map S.val x.property⟩
  map_zero' := by apply RingOfIntegers.ext; rfl
  map_one' := by apply RingOfIntegers.ext; rfl
  map_add' _ _ := by apply RingOfIntegers.ext; rfl
  map_mul' _ _ := by apply RingOfIntegers.ext; rfl

theorem fraction {a b : ZI} (hb : ρ b≠0) (he : x*algebraMap ZI AA b=algebraMap ZI AA a) :
    x ∈ store ρ :=
  ⟨ρ a/ρ b, a,b,hb,by rw [mul_comm,he],(mul_div_cancel₀ _ hb).symm⟩

theorem valuation {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] (ρ : ZI →+* k) (x : AA) :
    x∈store ρ ∨ x⁻¹∈store ρ := by
  by_cases hx : x=0
  · exact Or.inl (hx.symm ▸ (store ρ).zero_mem)
  let S := IntermediateField.adjoin ℚ ({x}:Set AA)
  let _ : FiniteDimensional ℚ S := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R:=ℚ) x)
  let _ : NumberField S := NumberField.of_module_finite ℚ S
  let j := integerMap S
  let π := ρ.comp j
  have hv : RingHom.ker π≠⊥ := by
    intro he
    have hl : (ℓ:RingOfIntegers S)∈RingHom.ker π := by
      rw [RingHom.mem_ker,map_natCast,CharP.cast_eq_zero k ℓ]
    rw [he,Ideal.mem_bot] at hl
    exact (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) hl
  let v : HeightOneSpectrum (RingOfIntegers S) := ⟨RingHom.ker π,RingHom.ker_isPrime π,hv⟩
  let z : S := ⟨x,IntermediateField.mem_adjoin_simple_self ℚ x⟩
  obtain ⟨a,b,he⟩ := v.exists_primeCompl_mul_eq_or_mul_eq z
  have hb : ρ (j b.val)≠0 := b.property
  rcases he with h|h
  · exact Or.inl (fraction (a:=j a) hb (congrArg S.val h))
  · apply Or.inr
    apply fraction (a:=j a) hb
    have h' : x*algebraMap ZI AA (j a)=algebraMap ZI AA (j b.val) := congrArg S.val h
    rw [←h',inv_mul_cancel_left₀ hx]

end ReciprocalSums.EllipticCurves.Good
