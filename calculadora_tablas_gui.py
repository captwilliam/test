import tkinter as tk
from tkinter import ttk, messagebox
from sympy import Symbol
from sympy.logic.boolalg import Implies, Equivalent
from sympy.parsing.sympy_parser import parse_expr
import re


# --- NORMALIZACIÓN ---
# Convierte diferentes símbolos lógicos a un formato estándar
# para que el parser los pueda entender correctamente
def normalize_formula(text):
    text = text.strip().upper()
    text = text.replace("↔️", "<->")
    text = text.replace("→", "->")
    text = text.replace("¬", "~")
    text = text.replace("∧", "&")
    text = text.replace("∨", "|")
    return text


# --- VALIDACIÓN DE PARÉNTESIS ---
# Revisa que los paréntesis estén balanceados correctamente
# evitando errores al momento de interpretar la fórmula
def check_parentheses_balance(text):
    stack = 0
    for c in text:
        if c == "(":
            stack += 1
        elif c == ")":
            stack -= 1
        if stack < 0:
            return False
    return stack == 0


# --- BUSCAR OPERADOR PRINCIPAL ---
# Busca un operador lógico que esté fuera de cualquier paréntesis
# Esto es clave para poder separar correctamente la expresión
def find_main_operator(text, operator):
    level = 0
    for i in range(len(text)):
        if text[i] == "(":
            level += 1
        elif text[i] == ")":
            level -= 1
        elif level == 0:
            if text[i:i+len(operator)] == operator:
                return i
    return -1


# --- PARSER RECURSIVO ---
# Convierte la fórmula escrita por el usuario en una expresión
# que SymPy pueda interpretar (IMPLIES, IFF, etc.)
def convert_to_sympy(text):
    text = normalize_formula(text)

    # Si toda la expresión está entre paréntesis, se eliminan
    # para evitar niveles innecesarios de recursión
    if text.startswith("(") and text.endswith(")"):
        return convert_to_sympy(text[1:-1])

    # Manejo del bicondicional (IFF)
    idx = find_main_operator(text, "<->")
    if idx != -1:
        left = text[:idx]
        right = text[idx+3:]
        return f"IFF({convert_to_sympy(left)}, {convert_to_sympy(right)})"

    # Manejo de la implicación
    idx = find_main_operator(text, "->")
    if idx != -1:
        left = text[:idx]
        right = text[idx+2:]
        return f"IMPLIES({convert_to_sympy(left)}, {convert_to_sympy(right)})"

    return text


# --- VARIABLES ---
# Extrae las variables proposicionales del texto
# evitando palabras reservadas como AND, OR, IMPLIES, etc.
def get_variables_from_text(text):
    text = normalize_formula(text)
    tokens = re.findall(r"\b[A-Z][A-Z0-9_]*\b", text)
    banned = ["IMPLIES", "IFF", "TRUE", "FALSE", "AND", "OR", "NOT"]
    return list(dict.fromkeys([t for t in tokens if t not in banned]))


# --- PARSE FINAL ---
# Convierte el texto en una expresión lógica de SymPy
# usando el diccionario de símbolos previamente creado
def parse_formula(formula_text, symbols):
    if not check_parentheses_balance(formula_text):
        raise ValueError(f"Paréntesis desbalanceados en: {formula_text}")

    text = convert_to_sympy(formula_text)

    local_dict = symbols.copy()
    local_dict["IMPLIES"] = Implies
    local_dict["IFF"] = Equivalent

    try:
        return parse_expr(text, local_dict=local_dict, evaluate=False)
    except Exception:
        raise ValueError(f"Fórmula inválida: {formula_text}")


# --- TABLA DE VERDAD ---
# Genera todas las combinaciones posibles de valores de verdad
def make_combinations(n):
    return [[(number >> (n - 1 - bit)) & 1 == 1 for bit in range(n)] for number in range(2 ** n)]


# Obtiene todos los subcomponentes de una expresión lógica
# (sirve para mostrar columnas intermedias en la tabla)
def collect_components(expr):
    components = set()
    stack = [expr]
    while stack:
        current = stack.pop()
        components.add(current)
        stack.extend(current.args)
    return sorted(list(components), key=lambda x: (len(str(x)), str(x)))


# Elimina duplicados manteniendo el orden original
def unique_keep_order(items):
    seen = set()
    out = []
    for x in items:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


# Función principal que construye toda la tabla de verdad
# Evalúa cada combinación y determina si el argumento es válido
def build_truth_table(premises, conclusion):
    all_text = " ".join(premises) + " " + conclusion
    variables = list(dict.fromkeys(get_variables_from_text(all_text)))

    if not variables:
        raise ValueError("No se encontraron variables.")

    symbols = {v: Symbol(v, boolean=True) for v in variables}
    prem_exprs = [parse_formula(p, symbols) for p in premises]
    concl_expr = parse_formula(conclusion, symbols)

    # Recolecta todos los componentes lógicos
    comps = []
    for e in prem_exprs:
        comps.extend(collect_components(e))
    comps.extend(collect_components(concl_expr))
    comps = unique_keep_order(comps)

    rows = []
    for values in make_combinations(len(variables)):
        subs = {symbols[variables[i]]: values[i] for i in range(len(variables))}
        row = {v: values[i] for i, v in enumerate(variables)}

        # Evalúa cada componente en cada combinación
        for c in comps:
            row[str(c)] = bool(c.subs(subs))
        rows.append(row)

    # Filas críticas: donde todas las premisas son verdaderas
    critical_rows = [i for i, r in enumerate(rows) if all(r[str(pe)] for pe in prem_exprs)]

    # El argumento es válido si en todas las filas críticas la conclusión también es verdadera
    is_valid = all(rows[r][str(concl_expr)] for r in critical_rows) if critical_rows else True

    return {
        "variables": variables,
        "components": comps,
        "rows": rows,
        "critical_rows": critical_rows,
        "is_valid": is_valid
    }


# --- GUI ---
# Interfaz gráfica que permite al usuario ingresar premisas,
# generar la tabla de verdad y visualizar si el argumento es válido
class CalculadoraGUI:
    def __init__(self, root):
        self.root = root
        self.root.title("Calculadora de Tablas de Verdad Pro")
        self.root.geometry("900x650")

        # Se crea un canvas con scroll para manejar tablas grandes
        container = ttk.Frame(root)
        container.pack(fill="both", expand=True)

        self.canvas = tk.Canvas(container)
        scrollbar = ttk.Scrollbar(container, orient="vertical", command=self.canvas.yview)

        self.scrollable_frame = ttk.Frame(self.canvas)
        self.scroll_window = self.canvas.create_window((0, 0), window=self.scrollable_frame, anchor="nw")

        self.canvas.configure(yscrollcommand=scrollbar.set)

        self.canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")

        # Ajusta dinámicamente el área del scroll
        def on_configure(event):
            self.canvas.configure(scrollregion=self.canvas.bbox("all"))

        self.scrollable_frame.bind("<Configure>", on_configure)

        # Permite que el contenido se adapte al ancho de la ventana
        def resize_width(event):
            self.canvas.itemconfig(self.scroll_window, width=event.width)

        self.canvas.bind("<Configure>", resize_width)

        # Control del scroll con el mouse
        def _on_mousewheel(event):
            first, last = self.canvas.yview()

            if event.delta > 0 and first <= 0:
                return
            if event.delta < 0 and last >= 1:
                return

            self.canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")

        self.canvas.bind("<Enter>", lambda e: self.canvas.bind_all("<MouseWheel>", _on_mousewheel))
        self.canvas.bind("<Leave>", lambda e: self.canvas.unbind_all("<MouseWheel>"))

        main_frame = ttk.Frame(self.scrollable_frame, padding="15")
        main_frame.pack(fill=tk.BOTH, expand=True)

        # Texto de ayuda para el usuario
        ayuda = (
            "Operadores:\n"
            "AND: ∧  |  &\n"
            "OR:  ∨  |  |\n"
            "NOT: ¬  |  ~\n"
            "IMPLIES: →  |  ->\n"
            "IFF: ↔️  |  <->"
        )

        ttk.Label(main_frame, text=ayuda, foreground="blue", justify=tk.LEFT).pack(anchor=tk.W, pady=5)
        ttk.Separator(main_frame).pack(fill=tk.X, pady=10)

        # Entrada del número de premisas
        ttk.Label(main_frame, text="Número de premisas:", font=('Helvetica', 10, 'bold')).pack(anchor=tk.W)

        self.num_premisas = tk.IntVar(value=2)
        ttk.Spinbox(main_frame, from_=1, to=15, textvariable=self.num_premisas, width=5).pack(anchor=tk.W)

        ttk.Button(main_frame, text="Generar campos", command=self.generar_campos).pack(pady=5)

        self.frame_premisas = ttk.Frame(main_frame)
        self.frame_premisas.pack(fill=tk.X)

        self.premisas_entries = []

        ttk.Label(main_frame, text="Conclusión:", font=('Helvetica', 10, 'bold')).pack(anchor=tk.W, pady=(10, 0))
        self.ent_conclusion = ttk.Entry(main_frame)
        self.ent_conclusion.pack(fill=tk.X)
        self.ent_conclusion.insert(0, "Q")

        ttk.Button(main_frame, text="Generar Tabla y Validar", command=self.procesar).pack(pady=15)

        self.lbl_validez = ttk.Label(main_frame, text="Esperando datos...", font=('Helvetica', 12, 'bold'))
        self.lbl_validez.pack()

        self.frame_tabla = ttk.Frame(main_frame)
        self.frame_tabla.pack(fill=tk.BOTH, expand=True)

        self.tree = ttk.Treeview(self.frame_tabla, show='headings')
        vsb = ttk.Scrollbar(self.frame_tabla, orient="vertical", command=self.tree.yview)
        hsb = ttk.Scrollbar(self.frame_tabla, orient="horizontal", command=self.tree.xview)

        self.tree.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)

        self.tree.grid(row=0, column=0, sticky='nsew')
        vsb.grid(row=0, column=1, sticky='ns')
        hsb.grid(row=1, column=0, sticky='ew')

        self.frame_tabla.grid_rowconfigure(0, weight=1)
        self.frame_tabla.grid_columnconfigure(0, weight=1)

        self.generar_campos()

    # Genera dinámicamente los inputs de premisas
    def generar_campos(self):
        for w in self.frame_premisas.winfo_children():
            w.destroy()

        self.premisas_entries.clear()

        for i in range(self.num_premisas.get()):
            ttk.Label(self.frame_premisas, text=f"Premisa {i+1}:").pack(anchor=tk.W)
            e = ttk.Entry(self.frame_premisas)
            e.pack(fill=tk.X, pady=2)
            self.premisas_entries.append(e)

    # Procesa los datos ingresados y construye la tabla
    def procesar(self):
        for item in self.tree.get_children():
            self.tree.delete(item)

        premisas = [e.get().strip() for e in self.premisas_entries if e.get().strip()]
        conclusion = self.ent_conclusion.get().strip()

        try:
            res = build_truth_table(premisas, conclusion)

            headers = res["variables"] + [str(c) for c in res["components"] if str(c) not in res["variables"]]
            self.tree["columns"] = headers

            for h in headers:
                self.tree.heading(h, text=h)
                self.tree.column(h, anchor=tk.CENTER, width=100)

            # Inserta cada fila de la tabla
            for i, row in enumerate(res["rows"]):
                vals = ["V" if row[h] else "F" for h in headers]
                tag = ('critical',) if i in res["critical_rows"] else ()
                self.tree.insert("", tk.END, values=vals, tags=tag)

            # Resalta filas críticas
            self.tree.tag_configure('critical', background='#e1f5fe')

            # Muestra si el argumento es válido o no
            self.lbl_validez.config(
                text="✓ ARGUMENTO VÁLIDO" if res["is_valid"] else "✗ ARGUMENTO INVÁLIDO",
                foreground="green" if res["is_valid"] else "red"
            )

        except Exception as e:
            messagebox.showerror("Error", str(e))


if __name__ == "__main__":
    root = tk.Tk()
    app = CalculadoraGUI(root)
    root.mainloop()
