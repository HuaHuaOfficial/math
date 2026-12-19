import ReciprocalSums.DescentCohomology.CTInertia
import ReciprocalSums.Diophantine.GeometricReduction
import ReciprocalSums.Diophantine.GeometricIsogeny
import ReciprocalSums.Isogenies.Action

/-!
# Absolute inertia on the actual two-primary geometric coefficients

Use the same rational model, not an abstract rank-two representation.
Away from 2 and the three integral discriminant factors, specialization
is injective on all 2-power torsion of the split curve.  Pass to the
quotient model J(m,-1) via its genuine isogeny.  The coordinates in the
quadratic closure are transported using the same intertwiner as the
strict family.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.DescentCohomology.Wires WeierstrassCurve NumberField Ideal
open ReciprocalSums.OnePlace
open scoped Classical Pointwise

variable {k p a r : ℕ} {m ε : ℚ} {g : GI} {S : Finset ℕ}

def bad (m : ℚ) : ℕ := m.den*m.num.natAbs*(m.den-m.num.natAbs)

theorem numerator (s : Sample k ε m) :
    0 < m.num.natAbs ∧ m.num.natAbs < m.den ∧
      (m.den:AA) * ι ℚ m=(m.num.natAbs:AA) := by
  have hn := Rat.num_pos.mpr s.gates.1
  have hh : (m.num.natAbs:ℤ)=m.num := by rw [Int.natCast_natAbs,abs_of_pos hn]
  have hu : (m.num.natAbs:ℚ)=m.num := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) hh
  refine ⟨Int.natAbs_pos.mpr hn.ne',?_,?_⟩
  · have hd : 0<(m.den:ℚ) := by exact_mod_cast m.den_pos
    have ht : (m.num.natAbs:ℚ) < m.den := by
      rw [hu,←Rat.den_mul_eq_num m]
      simpa only [mul_one] using mul_lt_mul_of_pos_left s.gates.2.1 hd
    exact_mod_cast ht
  exact (show (m.den:AA) * ι ℚ m=(m.num.natAbs:AA) from by
    have he : (m.den:ℚ)*m=(m.num.natAbs:ℚ) := (Rat.den_mul_eq_num m).trans hu.symm
    simpa only [map_natCast,map_mul] using congrArg (ι ℚ) he)

theorem bad_ne (s : Sample k ε m) : bad m≠0 :=
  mul_ne_zero (mul_ne_zero m.den_pos.ne' (numerator s).1.ne')
    (Nat.sub_pos_of_lt (numerator s).2.1).ne'

theorem exact_at {L : Type} [Field L] {ρ : ZI →+* L} {u : L}
    (s : Sample k ε m) [Fact p.Prime] [CharP L p]
    (hx : Sp ρ (ι ℚ m) u) (hd₀ : (E (ι ℚ m)).Δ≠0) (hd₁ : (E u).Δ≠0)
    (hi : Inertia ρ g) (P : Geom m) (hP : (2:ℕ)^a • P=0) : act m g P=P := by
  obtain ⟨f,hf⟩ := specialization (ℓ:=p) hx hd₀ hd₁ (ReciprocalSums.Shear.sample_frame s).half
  apply sub_eq_zero.mp
  apply (exact_two hx hd₀ hd₁ hf).inj_tors a
  · change (2:ℕ)^a • (actHom m g P-P)=0
    rw [smul_sub,←map_nsmul,hP,map_zero,sub_zero]
  rw [map_sub,inertia_eq hf hi,sub_self]

theorem at_odd (s : Sample k ε m) [Fact p.Prime]
    (hp : ¬p∣2) (ho : ¬p∣bad m) (hg : AtInertia p g)
    (P : Geom m) (hP : (2:ℕ)^a • P=0) : act m g P=P := by
  obtain ⟨Q,hQ,hc,hg⟩ := hg
  let L := FractionRing (ZI ⧸ Q)
  let : CharP L p := IsFractionRing.charP (ZI ⧸ Q) p
  let ρ := (algebraMap (ZI ⧸ Q) L).comp (Ideal.Quotient.mk Q)
  have hi : Inertia ρ g := fun x => congrArg (algebraMap (ZI ⧸ Q) L) (hg x)
  have h₂ : (2:L)≠0 := by simpa using mt (CharP.cast_eq_zero_iff L p 2).mp hp
  have hb : (bad m:L)≠0 := mt (CharP.cast_eq_zero_iff L p _).mp ho
  obtain ⟨_,hl,he⟩ := numerator s
  rw [bad,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl.le] at hb
  obtain ⟨h,hne⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨hd,hn⟩ := mul_ne_zero_iff.mp h
  let u := (m.num.natAbs:L)/m.den
  have hu : u≠0 := div_ne_zero hn hd
  have hu' : 1-u≠0 := by
    refine sub_ne_zero.mpr fun h => hne (sub_eq_zero.mpr ?_)
    exact (one_mul _).symm.trans ((div_eq_iff hd).mp h.symm).symm
  have hx : Sp ρ (ι ℚ m) u := by
    exact ⟨m.num.natAbs,m.den,by rw [map_natCast];exact hd,
      by rw [map_natCast,map_natCast];exact he.symm,by rw [map_natCast,map_natCast];exact (mul_div_cancel₀ _ hd).symm⟩
  have hd₀ : (E (ι ℚ m)).Δ≠0 := delta_ne
    ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.1.ne')
    ((map_ne_one_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.2.1.ne)
  have hd₁ : (E u).Δ≠0 := by
    rw [discriminant,show (16:L)=2^4 by norm_num]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ hu))
      (pow_ne_zero _ hu')
  exact exact_at (p:=p) s hx hd₀ hd₁ hi P hP

theorem quotient_fixed (s : Sample k ε m)
    (h : ∀ Q : Geom m, (2:ℕ)^(a+1) • Q=0 → act m g Q=Q)
    (P : ReciprocalSums.SelmerCompanions.Geom m (-1)) (hP : (2:ℕ)^a • P=0) :
    ReciprocalSums.SelmerCompanions.act m (-1) g P=P := by
  have hm := (map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.1.ne'
  have hl := (map_ne_one_iff (ι ℚ) (ι ℚ).injective).mpr s.gates.2.1.ne
  have hd : ι ℚ (-1)≠0 := by simp
  have hr : (1:AA)^2= -(ι ℚ (-1)) := by simp
  obtain ⟨Q,rfl⟩ := Isog.geometric_surj hm hl hd hr P
  have hQ : (2:ℕ)^(a+1) • Q=0 := by
    rw [pow_succ',mul_smul]
    exact Isog.geometric_kernel hm hl hd hr _ (by rw [map_nsmul,hP])
  have he := Isog.map_compat (hm:=hm) (hl:=hl) (hd:=hd) (hr:=hr)
    (hn:=hm) (hn':=hl) (hb:=hd) (ht:=hr) g.toRingHom (g.commutes m)
      (g.commutes (-1)) (map_one _) Q
  exact he.trans (congrArg (Isog.mapPoint hm hl hd hr) (h Q hQ))

variable {K : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {σ : Γ K}

theorem change_base (he : Intertwines i ρ)
    (h : ∀ Q : ReciprocalSums.SelmerCompanions.Geom m (-1), (2:ℕ)^a • Q=0 →
      ReciprocalSums.SelmerCompanions.act m (-1) (ρ σ).val Q=Q)
    (P : ReciprocalSums.SelmerCompanions.Geom (m:K) (-1)) (hP : (2:ℕ)^a • P=0) :
    ReciprocalSums.SelmerCompanions.act (m:K) (-1) σ P=P := by
  have hm : i.symm.toRingHom (ι K (m:K))=ι ℚ m := by simp
  have hd : i.symm.toRingHom (ι K (-1))=ι ℚ (-1) := by simp
  let f : ReciprocalSums.SelmerCompanions.Geom (m:K) (-1) →+ ReciprocalSums.SelmerCompanions.Geom m (-1) :=
    ReciprocalSums.SelmerCompanions.pointHom i.symm.toRingHom hm hd
  have ho (x : Ω K) : i.symm (σ x)=(ρ σ).val (i.symm x) := by
    apply i.injective
    rw [he,i.apply_symm_apply,i.apply_symm_apply]
  have hc : f (ReciprocalSums.SelmerCompanions.act (m:K) (-1) σ P)=ReciprocalSums.SelmerCompanions.act m (-1) (ρ σ).val (f P) := by
    change ReciprocalSums.SelmerCompanions.onPoints i.symm.toRingHom hm hd (ReciprocalSums.SelmerCompanions.act _ _ _ P) =
      ReciprocalSums.SelmerCompanions.act m (-1) (ρ σ).val (ReciprocalSums.SelmerCompanions.onPoints i.symm.toRingHom hm hd P)
    cases P with
    | zero => rfl
    | some x y h =>
      rw [ReciprocalSums.SelmerCompanions.act_some,ReciprocalSums.SelmerCompanions.onPoints_some,ReciprocalSums.SelmerCompanions.onPoints_some,ReciprocalSums.SelmerCompanions.act_some,
        Affine.Point.some.injEq]
      exact ⟨ho x,ho y⟩
  apply ReciprocalSums.SelmerCompanions.onPoints_injective i.symm.toRingHom hm hd
  exact hc.trans (h _ (by rw [←map_nsmul,hP,map_zero]))

theorem outside_prime (ht : σ∈outside ρ r S) :
    (ρ σ).val=1 ∨ ∃ p : ℕ, p.Prime ∧ ¬p ∣ 2 ∧ p∉S ∧ AtInertia p (ρ σ).val := by
  obtain ⟨⟨Q,hQ,hw,hg⟩,hS⟩ := ht
  by_cases hz : Q=⊥
  · subst Q
    exact Or.inl (zero_prime hg)
  obtain ⟨p,hp,hpq⟩ := downstairs hz
  have h2 : ¬p ∣ 2 := by
    intro h
    have hh : (2:ZI)∈Q := by
      have h' : (p:ZI) ∣ (2:ZI) := by
        obtain ⟨u,hu⟩ := h
        refine ⟨(u:ZI),?_⟩
        simpa only [Nat.cast_ofNat,Nat.cast_mul] using congrArg (fun z : ℕ => (z:ZI)) hu
      exact Q.mem_of_dvd h' hpq
    exact hw (Q.mul_mem_right _ hh)
  have hh : AtInertia p (ρ σ).val := ⟨Q,hQ,prime_char hp hpq,hg⟩
  exact Or.inr ⟨p,hp,h2,fun hx => hS p hx hh,hh⟩

theorem fixed (s : Sample k ε m) (he : Intertwines i ρ)
    (hS : divisors (bad m) ⊆ S) (ht : σ∈outside ρ r S)
    (P : ReciprocalSums.SelmerCompanions.Geom (m:K) (-1)) (hP : (2:ℕ)^a • P=0) :
    ReciprocalSums.SelmerCompanions.act (m:K) (-1) σ P=P := by
  refine change_base he ?_ P hP
  intro Q hQ
  rcases outside_prime ht with h|⟨p,hp,h₂,hpS,hpI⟩
  · rw [h]
    exact ReciprocalSums.SelmerCompanions.act_one Q
  let : Fact p.Prime := ⟨hp⟩
  have hb : ¬p ∣ bad m := by
    intro h
    exact hpS (hS (Finset.mem_erase.mpr ⟨fun e => h₂ (dvd_of_eq e),
      Nat.mem_primeFactors.mpr ⟨hp,h,bad_ne s⟩⟩))
  exact quotient_fixed s (fun _ hx => at_odd s h₂ hb hpI _ hx) Q hQ

theorem directions (ht : σ∈outside ρ r S)
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic} (hθ : Visible K.fixingSubgroup S θ)
    {n : ℕ} {b : K.fixingSubgroup} {ψ : K.fixingSubgroup →* Digit n}
    (hψ : Signed r b ψ) : θ (ρ σ)=1 ∧ ψ (ρ σ)=1 := by
  refine ⟨?_,?_⟩
  · rcases outside_prime ht with h|⟨p,hp,h₂,_,hpI⟩
    · rw [show ρ σ=1 from Subtype.ext h,map_one]
    exact hθ.2.2.2.1 _ ⟨(ρ σ).property,p,hp,h₂,hpI⟩
  obtain ⟨Q,hQ,hw,hg⟩ := ht.1
  exact hψ.2.2.1 _ ⟨Q,hQ,fun h => hw (Q.mul_mem_left _ h),hg⟩

end ReciprocalSums.DescentCohomology.Geometry
