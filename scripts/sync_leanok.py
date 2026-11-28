import json
import re

# Загружаем статус из Lean (путь может немного отличаться в зависимости от настроек blueprint)
with open('blueprint/lean_decls/decl.json', 'r') as f:
    decls = json.load(f)

with open('blueprint/src/content.tex', 'r', encoding='utf-8') as f:
    tex_content = f.read()

# Ищем все блоки \begin{theorem}...\end{theorem} (и леммы, предложения)
pattern = re.compile(r'\\begin\{(theorem|lemma|proposition)\}(.*?)\\end\{\1\}', re.DOTALL)

def replacer(match):
    env_type = match.group(1)
    body = match.group(2)
    
    # Ищем, к какой Lean-декларации привязан этот блок
    lean_match = re.search(r'\\lean\{([^}]+)\}', body)
    if lean_match:
        decl_name = lean_match.group(1)
        # Если Lean подтверждает, что доказательство есть (нет sorry)
        if decl_name in decls and not decls[decl_name].get('has_sorry', True):
            # Если \leanok еще нет в \begin{proof}, добавляем его
            if r'\begin{proof}' in body and r'\leanok' not in body.split(r'\begin{proof}')[1]:
                body = body.replace(r'\begin{proof}', r'\begin{proof}' + '\n\\leanok')
    
    return f'\\begin{{{env_type}}}{body}\\end{{{env_type}}}'

new_tex_content = pattern.sub(replacer, tex_content)

with open('blueprint/src/content.tex', 'w', encoding='utf-8') as f:
    f.write(new_tex_content)

print("Автоматическая простановка \\leanok завершена!")