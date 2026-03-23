import tkinter as tk
from tkinter import ttk, messagebox
from sympy import Symbol
from sympy.logic.boolalg import Implies, Equivalent
from sympy.parsing.sympy_parser import parse_expr
import re

#funciones logicas

def normalize_formula(text):
    text = text.strip()
    text = text.replace("<->", " IFF ").replace("↔️", " IFF ")
    text = text.replace("->", " IMPLIES ").replace("→", " IMPLIES ")
    text = text.replace("¬", "~").replace("!", "~")
    text = text.replace("∧", "&").replace("∨", "|")
    return text


def get_variables_from_text(text):
    text = normalize_formula(text)
    tokens = re.findall(r"\b[A-Za-z][A-Za-z0-9_]*\b", text)
    banned = ["IMPLIES", "IFF", "True", "False", "And", "Or", "Not"]
    variables = []
    for t in tokens:
        if t not in banned and t not in variables:
            variables.append(t)
    return variables


def convert_implies_and_iff(text):
    text = normalize_formula(text)
    if text.startswith("(") and text.endswith(")"):
        text = text[1:-1].strip()
    while " IMPLIES " in text:
        parts = text.split(" IMPLIES ", 1)
        text = f"IMPLIES({parts[0].strip()}, {parts[1].strip()})"
    while " IFF " in text:
        parts = text.split(" IFF ", 1)
        text = f"IFF({parts[0].strip()}, {parts[1].strip()})"
    return text


def parse_formula(formula_text, symbols):
    text = convert_implies_and_iff(formula_text)
    local_dict = symbols.copy()
    local_dict["IMPLIES"] = Implies
    local_dict["IFF"] = Equivalent
    try:
        return parse_expr(text, local_dict=local_dict, evaluate=False)
    except Exception as e:
        raise ValueError(f"Fórmula inválida: {formula_text}")


def make_combinations(n):
    combos = []
    for number in range(2 ** n):
        row = [(True if (number >> (n - 1 - bit)) & 1 else False) for bit in range(n)]
        combos.append(row)
    return combos


def collect_components(expr):
    components_set = {expr}
    stack = [expr]
    while stack:
        current = stack.pop()
        components_set.add(current)
        for child in current.args:
            stack.append(child)
    components = list(components_set)
    components.sort(key=lambda x: (len(str(x)), str(x)))
    return components


def unique_keep_order(items):
    seen = set()
    out = []
    for x in items:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def build_truth_table(premises, conclusion):
    all_text = " ".join(premises) + " " + conclusion
    variables = get_variables_from_text(all_text)
    if not variables: raise ValueError("No se encontraron variables.")

    symbols = {v: Symbol(v, boolean=True) for v in variables}
    prem_exprs = [parse_formula(p, symbols) for p in premises]
    concl_expr = parse_formula(conclusion, symbols)

    comps = []
    for e in prem_exprs: comps += collect_components(e)
    comps += collect_components(concl_expr)
    comps = unique_keep_order(comps)

    combos = make_combinations(len(variables))
    rows = []
    for values in combos:
        subs = {symbols[variables[i]]: values[i] for i in range(len(variables))}
        row = {v: values[i] for i, v in enumerate(variables)}
        for c in comps:
            row[str(c)] = bool(c.subs(subs))
        rows.append(row)

    critical_rows = []
    for r_idx, r_data in enumerate(rows):
        if all(r_data[str(pe)] for pe in prem_exprs):
            critical_rows.append(r_idx)

    is_valid = all(rows[r][str(concl_expr)] for r in critical_rows) if critical_rows else True

    return {
        "variables": variables, "components": comps,
        "rows": rows, "critical_rows": critical_rows, "is_valid": is_valid
    }


#interfaz grafica

class CalculadoraGUI:
    def __init__(self, root):
        self.root = root
        self.root.title("Calculadora de Tablas de Verdad Pro")
        self.root.geometry("900x600")
        #Contenedor Principal
        main_frame = ttk.Frame(root, padding="20")
        main_frame.pack(fill=tk.BOTH, expand=True)
        #Entradas
        ttk.Label(main_frame, text="Premisas (separadas por coma):", font=('Helvetica', 10, 'bold')).pack(anchor=tk.W)
        self.ent_premisas = ttk.Entry(main_frame, width=80)
        self.ent_premisas.pack(fill=tk.X, pady=5)
        self.ent_premisas.insert(0, "p -> q, p")

        ttk.Label(main_frame, text="Conclusión:", font=('Helvetica', 10, 'bold')).pack(anchor=tk.W, pady=(10, 0))
        self.ent_conclusion = ttk.Entry(main_frame, width=80)
        self.ent_conclusion.pack(fill=tk.X, pady=5)
        self.ent_conclusion.insert(0, "q")
        #Botón Calcular
        self.btn_calcular = ttk.Button(main_frame, text="Generar Tabla y Validar", command=self.procesar)
        self.btn_calcular.pack(pady=15)
        #Resultado de Validez
        self.lbl_validez = ttk.Label(main_frame, text="Esperando datos...", font=('Helvetica', 12, 'bold'))
        self.lbl_validez.pack(pady=5)
        #Tabla (Treeview)
        self.frame_tabla = ttk.Frame(main_frame)
        self.frame_tabla.pack(fill=tk.BOTH, expand=True)

        self.tree = ttk.Treeview(self.frame_tabla, show='headings')
        self.vsb = ttk.Scrollbar(self.frame_tabla, orient="vertical", command=self.tree.yview)
        self.hsb = ttk.Scrollbar(self.frame_tabla, orient="horizontal", command=self.tree.xview)
        self.tree.configure(yscrollcommand=self.vsb.set, xscrollcommand=self.hsb.set)

        self.tree.grid(column=0, row=0, sticky='nsew')
        self.vsb.grid(column=1, row=0, sticky='ns')
        self.hsb.grid(column=0, row=1, sticky='ew')
        self.frame_tabla.grid_columnconfigure(0, weight=1)
        self.frame_tabla.grid_rowconfigure(0, weight=1)

    def procesar(self):
        #Limpiar tabla
        for item in self.tree.get_children():
            self.tree.delete(item)

        premisas_raw = self.ent_premisas.get().split(",")
        premisas = [p.strip() for p in premisas_raw if p.strip()]
        conclusion = self.ent_conclusion.get().strip()

        if not conclusion:
            messagebox.showerror("Error", "Debes ingresar al menos una conclusión.")
            return

        try:
            res = build_truth_table(premisas, conclusion)
            #Definir columnas
            headers = res["variables"] + [str(c) for c in res["components"] if str(c) not in res["variables"]]
            self.tree["columns"] = headers

            for h in headers:
                self.tree.heading(h, text=h)
                self.tree.column(h, width=100, anchor=tk.CENTER)
            #Insertar filas
            for i, row_data in enumerate(res["rows"]):
                valores = ["V" if row_data[h] else "F" for h in headers]
                tags = ()
                if i in res["critical_rows"]:
                    tags = ('critical',)

                self.tree.insert("", tk.END, values=valores, tags=tags)

            self.tree.tag_configure('critical', background='#e1f5fe')  # Azul claro para filas críticas
            #mostrar validez
            if res["is_valid"]:
                self.lbl_validez.config(text="✓ ARGUMENTO VÁLIDO", foreground="green")
            else:
                self.lbl_validez.config(text="✗ ARGUMENTO INVÁLIDO", foreground="red")
        except Exception as e:
            messagebox.showerror("Error de Lógica", str(e))

if __name__ == "__main__":
    root = tk.Tk()
    app = CalculadoraGUI(root)
    root.mainloop()
