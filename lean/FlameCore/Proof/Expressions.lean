import FlameCore.Model.Expressions

namespace FlameCore

@[simp] theorem Projection.eval_lookup (p : Projection input output) (i : ColumnRef output t)
    (r : Row input) : (p.lookup i).eval r = (p.eval r).get i := by
  induction i with
  | here => cases p; rfl
  | there _ ih => cases p; apply ih

@[simp] theorem ScalarExpr.eval_subst (p : Projection input output) (e : ScalarExpr output t)
    (row : Row input) : (e.subst p).eval row = e.eval (p.eval row) := by
  induction e <;> simp_all [subst, eval]

end FlameCore
