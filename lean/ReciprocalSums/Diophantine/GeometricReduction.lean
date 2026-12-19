import ReciprocalSums.Diophantine.ProjectiveHom

/-! Frobenius and inertia equivariance at this same place, without
restriction to affine points or to coordinates with prime-field residue. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.Frobenius ReciprocalSums.Selmer WeierstrassCurve TateImage
open scoped Classical

variable {k L : Type} [Field k] [Field L] {ρ : ZI →+* k}
    {u : k} {X x : AA} {σ : Γ ℚ}

theorem project_map (f : k →+* L) {v : L} (h : f u=v)
    {p : Fin 3 → k} (hp : (leg u).Nonsingular p) :
    (leg v).Nonsingular (f ∘ p) ∧
      toPoint (v:=v) (f ∘ p)=onPoints f h (toPoint p) := by
  have he : (leg v).Nonsingular (f ∘ p) := by
    rw [←leg_map f _ h,Projective.map_nonsingular _ f.injective]
    exact hp
  refine ⟨he,?_⟩
  unfold toPoint
  by_cases hz : p 2=0
  · have hz' : (f ∘ p) 2=0 := by rw [Function.comp_apply,hz,map_zero]
    rw [Projective.Point.toAffine_of_Z_eq_zero hz',
      Projective.Point.toAffine_of_Z_eq_zero hz]
    rfl
  · have hz' : (f ∘ p) 2≠0 := (map_ne_zero_iff f f.injective).mpr hz
    rw [Projective.Point.toAffine_of_Z_ne_zero he hz',
      Projective.Point.toAffine_of_Z_ne_zero hp hz]
    apply (Affine.Point.some.injEq ..).mpr
    exact ⟨(map_div₀ f _ _).symm,(map_div₀ f _ _).symm⟩

theorem Sp.transfer {w : k} (hx : Sp ρ x w) (g : k →+* k)
    (hg : ∀ a : ZI, ρ (σ • a)=g (ρ a)) :
    Sp ρ (σ x) (g w) := by
  obtain ⟨a,b,hb,ha,h⟩ := hx
  refine ⟨σ • a,σ • b,by rw [hg];exact (map_ne_zero_iff g g.injective).mpr hb,?_,?_⟩
  · change σ (algebraMap ZI AA a)=σ (algebraMap ZI AA b)*σ x
    rw [ha,map_mul]
  · rw [hg,hg,h,map_mul]

theorem Carries.equivariant {m : ℚ} {P : Geom m} {Q : Points u}
    (h : Carries ρ P Q) (g : k →+* k) (hu : g u=u)
    (hg : ∀ a : ZI, ρ (σ • a)=g (ρ a)) :
    Carries ρ (act m σ P) (onPoints g hu Q) := by
  obtain ⟨v,hv,hr,rfl,rfl⟩ := h
  choose w hw hw' using fun i => lift_entry ((spec ρ (v i)).transfer g hg)
  have he : inc ρ ∘ w = σ.toRingHom ∘ (inc ρ ∘ v) := funext hw
  have he' : drop ρ ∘ w = g ∘ (drop ρ ∘ v) := funext hw'
  obtain ⟨h₁,h₂⟩ := project_map σ.toRingHom (σ.commutes m) hv
  obtain ⟨h₃,h₄⟩ := project_map g hu hr
  refine ⟨w,?_,?_,?_,?_⟩
  · rw [he]; exact h₁
  · rw [he']; exact h₃
  · rw [he]; exact h₂
  · rw [he']; exact h₄

def Inertia (ρ : ZI →+* k) (σ : Γ ℚ) : Prop := ∀ a : ZI, ρ (σ • a)=ρ a

theorem inertia_eq {m : ℚ} {f : Geom m →+ Points u}
    (h : ∀ P, Carries ρ P (f P)) (hg : Inertia ρ σ) (P : Geom m) :
    f (act m σ P)=f P := by
  have he : onPoints (RingHom.id k) (m:=u) rfl (f P)=f P := by
    cases f P <;> rfl
  exact ((h _).unique ((h P).equivariant (RingHom.id k) rfl hg)).trans he

theorem frob_eq {m : ℚ} {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {w : ZMod ℓ}
    {f : Geom m →+ Inert.Fiber k w}
    (h : ∀ P, Carries ρ P (f P)) (hg : Residual ℓ σ ρ) (P : Geom m) :
    f (act m σ P)=Inert.frob k w (f P) :=
  (h _).unique ((h P).equivariant (frobenius k ℓ) (Inert.from_base k w) hg)

end ReciprocalSums.EllipticCurves.Good
/-! Good reduction at any chosen arithmetic Frobenius, simultaneously
with its inertia subgroup. All signs and torsion conditions are derived. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.Selmer WeierstrassCurve TateImage Inert
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {K a p b : ℕ} {m ε : ℚ} {χ : Quad ℚ} {U : Axes (Geom m)}
    {τ γ : Γ ℚ}

theorem rat_place (ρ : ZI →+* k) (h : m.den<ℓ) :
    Sp ρ (ι ℚ m) (subfield k (muBar m ℓ)) := by
  obtain ⟨d,z,hd,hz,h'⟩ := Red.rat ρ h
  exact ⟨z,d,by rw [map_intCast];exact hd,
    by rw [map_intCast];exact hz,by rw [map_intCast];exact h'⟩

theorem good_fiber (k : Type) [Field k] [CharP k ℓ]
    {v : ZMod ℓ} (h : (E v).Δ≠0) : (E (subfield k v)).Δ≠0 := by
  have he := (map_ne_zero_iff (subfield k (ℓ:=ℓ)) (subfield k (ℓ:=ℓ)).injective).mpr h
  rw [discriminant,map_mul,map_mul,map_pow,map_pow,map_sub,map_one] at he
  rw [discriminant]
  have he₁₆ : subfield k (ℓ:=ℓ) 16=16 := by
    simpa only [Nat.cast_ofNat] using map_natCast (subfield k (ℓ:=ℓ)) 16
  rw [he₁₆] at he
  exact he

theorem choose_place (h : AbsoluteFrob ℓ γ) :
    ∃ (k : Type) (_h : Field k), CharP k ℓ ∧ IsAlgClosed k ∧
      ∃ ρ : ZI →+* k, Residual ℓ γ ρ := by
  obtain ⟨L,hL,hchar,π,hπ⟩ := materialize_place h
  refine ⟨AlgebraicClosure L,inferInstance,inferInstance,inferInstance,
    (algebraMap L (AlgebraicClosure L)).comp π,?_⟩
  intro z
  rw [RingHom.comp_apply,RingHom.comp_apply,hπ,map_pow]

abbrev fiber (m : ℚ) (ℓ : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [CharP k ℓ] :=
  Fiber k (muBar m ℓ)

structure Reduction (m : ℚ) (ℓ : ℕ) [Fact ℓ.Prime]
    {k : Type} [Field k] [CharP k ℓ] (ρ : ZI →+* k) (γ : Γ ℚ)
    (f : Geom m →+ fiber m ℓ k) : Prop where
  residue : Residual ℓ γ ρ
  carries : ∀ x, Carries ρ x (f x)
  special : Specializes f
  frobenius : ∀ x, f (act m γ x)=frob k (muBar m ℓ) (f x)
  inertia : ∀ σ, Inertia ρ σ → ∀ x, f (act m σ x)=f x

theorem reduce (s : Sample K ε m) (hd : m.den<ℓ) (h : (E (muBar m ℓ)).Δ≠0)
    (hg : Residual ℓ γ ρ) : ∃ f : Geom m →+ fiber m ℓ k, Reduction m ℓ ρ γ f := by
  have hx := rat_place ρ hd
  have he := good_fiber k h
  have hc : (E (ι ℚ m)).Δ≠0 := delta_ne
    ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.1.ne')
    ((map_ne_one_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.2.1.ne)
  obtain ⟨f,hf⟩ := specialization (ℓ:=ℓ) hx hc he (sample_frame s).half
  exact ⟨f,hg,hf,exact_two hx hc he hf,frob_eq hf hg,fun _ hi => inertia_eq hf hi⟩

theorem Reduction.analysis [IsAlgClosed k] {f : Geom m →+ fiber m ℓ k}
    (h : Reduction m ℓ ρ γ f) (s : Sample K ε m)
    (aux : Counted U χ τ p a b ℓ γ) (real : RealConj τ) (ha : 2≤a)
    {r t : ℤ} (hr : (ℓ:ℤ)+1=2^a*r) (ht : pointTrace m ℓ=2^a*t) :
    Analyzer (frob k (muBar m ℓ)) a r t := by
  obtain ⟨hp,hm⟩ := h.special.signs s real ha aux.toAuxiliary h.frobenius
  exact signed_sizes (good_fiber k aux.good) hp hm hr ht
    (h.special.identity s aux.toAuxiliary h.frobenius)

end ReciprocalSums.EllipticCurves.Good
