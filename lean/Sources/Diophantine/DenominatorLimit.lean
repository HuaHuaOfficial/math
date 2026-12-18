import DotsCovariant

/-! CP113. The universal property of the dyadic denominators.
This constructs a homomorphism from an actual compatible tower. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer
variable {S : Type} [AddCommGroup S]

theorem tate_ext {f g : Tate S} (h : ∀ n,
    f (dyadicModuleEquiv (denominator n)) = g (dyadicModuleEquiv (denominator n))) : f = g := by
  apply AddMonoidHom.ext
  intro u
  obtain ⟨x,rfl⟩ := dyadicModuleEquiv.surjective u
  obtain ⟨n,j,rfl⟩ := denominator_repr x
  rw [map_nsmul,map_nsmul,map_nsmul,h]

theorem cyclic_eval {n a b : ℕ} {x : S} (hx : (2:ℕ)^n • x = 0)
    (h : a • denominator n = b • denominator n) : a • x = b • x := by
  have he : ((a:ℤ)-b) • denominator n = 0 := by
    rw [sub_smul,natCast_zsmul,natCast_zsmul,h,sub_self]
  obtain ⟨k,hk⟩ := (denominator_dvd n _).mp he
  have hh : ((a:ℤ)-b) • x = 0 := by
    rw [hk,mul_comm,mul_smul,show (2:ℤ)^n = ((2:ℕ)^n : ℕ) by push_cast;rfl,
      natCast_zsmul,hx,smul_zero]
  rw [sub_smul,natCast_zsmul,natCast_zsmul,sub_eq_zero] at hh
  exact hh

theorem lift_compatible (x : ℕ → S) (h0 : x 0=0)
    (hl : ∀ n k : ℕ, (2:ℕ)^k • x (n+k) = x n) :
    ∃ f : Tate S, ∀ n, f (dyadicModuleEquiv (denominator n)) = x n := by
  have hk (n : ℕ) : (2:ℕ)^n • x n=0 := by simpa only [zero_add,h0] using hl 0 n
  choose N J h using (fun u : Dyadic => denominator_repr u)
  let F := fun u => J u • x (N u)
  have he (n j : ℕ) : F (j • denominator n) = j • x n := by
    let t := j • denominator n
    let k := N t
    have hh : J t • denominator k = j • denominator n := (h t).symm
    change J t • x k = j • x n
    rw [←hl k n, ←hl n k, add_comm n k, ←mul_smul,←mul_smul]
    apply cyclic_eval (hk _)
    rw [mul_smul,mul_smul,denominator_shift, add_comm k n,denominator_shift]
    exact hh
  let φ : Dyadic →+ S :=
    { toFun := F
      map_zero' := by
        have hF := he 0 0
        rw [zero_nsmul,zero_nsmul] at hF
        exact hF
      map_add' := by
        intro u v
        obtain ⟨n,i,rfl⟩ := denominator_repr u
        obtain ⟨k,j,rfl⟩ := denominator_repr v
        rw [←denominator_shift n k,←denominator_shift k n,add_comm k n,
          ←mul_smul,←mul_smul,←add_smul,he,he,he,add_smul] }
  refine ⟨φ.comp dyadicModuleEquiv.symm.toAddMonoidHom, fun n => ?_⟩
  change F (dyadicModuleEquiv.symm (dyadicModuleEquiv (denominator n)))=x n
  rw [AddEquiv.symm_apply_apply]
  simpa only [one_smul] using he n 1

end DotsCurve.Center
#print axioms DotsCurve.Center.tate_ext
#print axioms DotsCurve.Center.cyclic_eval
#print axioms DotsCurve.Center.lift_compatible
